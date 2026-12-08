#!/usr/bin/env bash

set -uo pipefail

SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
REPO_ROOT=$(cd -- "$SCRIPT_DIR/../.." && pwd -P)
PROFILE=${PROFILE:-lambda_api_role}
REGION=${REGION:-us-east-1}
FUNC_NAME=${FUNC_NAME:-bpmn-cwp-verify-function}
CLI_READ_TIMEOUT=${CLI_READ_TIMEOUT:-950}
TMP_ROOT=$(mktemp -d "${TMPDIR:-/tmp}/invoke-lambda-examples.XXXXXX") || exit 2
trap 'rm -rf -- "$TMP_ROOT"' EXIT

PYTHON=()
if [[ -n ${PYTHON_BIN:-} ]]; then
    read -r -a PYTHON <<<"$PYTHON_BIN"
    if ((${#PYTHON[@]} == 0)) || ! "${PYTHON[@]}" -c 'import sys; raise SystemExit(sys.version_info.major != 3)' >/dev/null 2>&1; then
        printf 'ERROR: PYTHON_BIN does not run Python 3: %s\n' "$PYTHON_BIN" >&2
        exit 2
    fi
else
    for candidate in 'python3' 'python' 'py -3'; do
        read -r -a candidate_command <<<"$candidate"
        if "${candidate_command[@]}" -c 'import sys; raise SystemExit(sys.version_info.major != 3)' >/dev/null 2>&1; then
            PYTHON=("${candidate_command[@]}")
            break
        fi
    done
    if ((${#PYTHON[@]} == 0)); then
        printf 'ERROR: Python 3 is required. Install it or set PYTHON_BIN to its executable.\n' >&2
        exit 2
    fi
fi

if ! command -v aws >/dev/null 2>&1; then
    printf 'ERROR: AWS CLI was not found on PATH.\n' >&2
    exit 2
fi

printf 'Lambda: %s (%s, profile %s)\n\n' "$FUNC_NAME" "$REGION" "$PROFILE"
printf '%-22s %-48s %s\n' 'EXAMPLE' 'RESULT' 'RUNTIME (SECONDS)'
printf '%-22s %-48s %s\n' '----------------------' '------' '-----------------'

overall_failure=0
case_count=0

while IFS= read -r -d '' example_dir; do
    example=${example_dir##*/}
    state_file="$example_dir/state.mmd"
    cwp_file="$example_dir/cwp.mmd"
    bpmn_file=''

    shopt -s nullglob
    candidates=("$example_dir"/workflow*.bpmn)
    shopt -u nullglob
    if ((${#candidates[@]} == 1)); then
        bpmn_file=${candidates[0]}
    elif ((${#candidates[@]} == 0)) && [[ -f "$example_dir/test_bpmn.bpmn" ]]; then
        bpmn_file="$example_dir/test_bpmn.bpmn"
    fi

    if [[ ! -f $state_file || ! -f $cwp_file || -z $bpmn_file ]]; then
        printf '%-22s %s\n' "$example" 'SKIP (missing state.mmd, cwp.mmd, or unambiguous BPMN file)'
        continue
    fi

    case_count=$((case_count + 1))
    payload="$TMP_ROOT/$example-payload.json"
    response="$TMP_ROOT/$example-response.json"
    metadata="$TMP_ROOT/$example-metadata.json"
    aws_error="$TMP_ROOT/$example-aws-error.txt"

    if ! "${PYTHON[@]}" - "$state_file" "$cwp_file" "$bpmn_file" >"$payload" <<'PY'
import json
import pathlib
import sys

state_path, cwp_path, bpmn_path = map(pathlib.Path, sys.argv[1:])
body = {
    "state": state_path.read_text(),
    "cwp": cwp_path.read_text(),
    "bpmn": bpmn_path.read_text(),
}
print(json.dumps({"body": json.dumps(body)}))
PY
    then
        printf '%-22s %s\n' "$example" 'FAIL (could not create payload)'
        overall_failure=1
        continue
    fi

    # AWS CLI installed on Windows may not understand Git Bash's /tmp paths.
    if command -v cygpath >/dev/null 2>&1; then
        aws_payload_path=$(cygpath -m "$payload")
    else
        aws_payload_path=$payload
    fi

    SECONDS=0
    if aws lambda invoke \
        --profile "$PROFILE" \
        --region "$REGION" \
        --function-name "$FUNC_NAME" \
        --cli-binary-format raw-in-base64-out \
        --cli-read-timeout "$CLI_READ_TIMEOUT" \
        --payload "fileb://$aws_payload_path" \
        "$response" >"$metadata" 2>"$aws_error"; then
        elapsed_seconds=$SECONDS
        result=$("${PYTHON[@]}" - "$metadata" "$response" <<'PY'
import json
import pathlib
import sys

metadata_path, response_path = map(pathlib.Path, sys.argv[1:])
try:
    metadata = json.loads(metadata_path.read_text())
except Exception:
    metadata = {}
try:
    response = json.loads(response_path.read_text())
except Exception:
    response = {}

def has_timeout(value):
    if isinstance(value, dict):
        return any(has_timeout(v) for v in value.values())
    if isinstance(value, list):
        return any(has_timeout(v) for v in value)
    return isinstance(value, str) and "timed out" in value.lower()

if has_timeout(response):
    print("TIMEOUT")
elif metadata.get("FunctionError"):
    print("FAIL (Lambda FunctionError)")
elif response.get("statusCode") == 200:
    print("SUCCESS")
elif response.get("statusCode"):
    print(f"FAIL (HTTP {response['statusCode']})")
else:
    print("FAIL (unrecognized Lambda response)")
PY
)
        printf '%-22s %-48s %s\n' "$example" "$result" "$elapsed_seconds"
        [[ $result == SUCCESS ]] || overall_failure=1
    else
        elapsed_seconds=$SECONDS
        if grep -Eqi 'timed out|read timeout|connect timeout' "$aws_error"; then
            result='TIMEOUT (AWS CLI request timed out; Lambda may still be running)'
        else
            result='FAIL (AWS CLI invocation error)'
        fi
        printf '%-22s %-48s %s\n' "$example" "$result" "$elapsed_seconds"
        sed 's/^/  /' "$aws_error"
        overall_failure=1
    fi
done < <(
    find "$SCRIPT_DIR" -mindepth 1 -maxdepth 1 -type d ! -name tmp -print0 | sort -z
)

if ((case_count == 0)); then
    printf '\nNo runnable example directories found.\n' >&2
    exit 2
fi

printf '\nInvoked %d example(s).\n' "$case_count"
exit "$overall_failure"
