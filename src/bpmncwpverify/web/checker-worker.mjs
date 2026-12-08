let checker;

async function loadChecker() {
  const manifestUrl = new URL('./checker/manifest.json', import.meta.url);
  const response = await fetch(manifestUrl, { cache: 'no-cache' });
  if (!response.ok) throw new Error(`Checker manifest returned HTTP ${response.status}`);

  const manifest = await response.json();
  const runtimeUrl = new URL(manifest.pyodide, manifestUrl);
  const { loadPyodide } = await import(runtimeUrl.href);
  const pyodide = await loadPyodide({ indexURL: new URL('.', runtimeUrl).href });
  const wheels = manifest.wheels.map((path) => new URL(path, manifestUrl).href);
  // The manifest contains all of the checker's dependencies as local wheels.
  await pyodide.loadPackage(wheels, { loadDeps: false });
  return pyodide.runPython(`
import json
from bpmncwpverify.core.checking import check_documents

def check_json(sources_json):
    return json.dumps(check_documents(json.loads(sources_json)))

check_json
`);
}

self.addEventListener('message', async ({ data: { id, sources } }) => {
  let phase = 'startup';
  try {
    checker ??= loadChecker();
    const check = await checker;
    phase = 'check';
    const documents = JSON.parse(check(JSON.stringify(sources)));
    self.postMessage({ id, documents });
  } catch (error) {
    const message = error instanceof Error ? error.message : String(error);
    self.postMessage({ id, error: { phase, message } });
  }
});
