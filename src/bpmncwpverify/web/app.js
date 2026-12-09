const byId = (id) => document.getElementById(id);
const documents = {
  bpmn: { editor: byId('bpmnText'), card: byId('bpmnContainer') },
  cwp: { editor: byId('mmdText'), card: byId('mmdContainer'), preview: byId('mermaidPreview') },
  state: { editor: byId('stateMmdText'), card: byId('stateMmdContainer'), preview: byId('stateMermaidPreview') },
};
const sourceChanges = new EventTarget();
const EDIT_DELAY_MS = 350;
const CHECK_TIMEOUT_MS = 30_000;
const CHECK_SYMBOLS = { passed: '', failed: '×', skipped: '–', incomplete: '?' };

let revision = 0;
let debounce;
let worker;
let inFlight;
let pending;
let checkTimeout;
let checkerFailure;
let mermaidLoadPromise;

function collectSources(localOnly) {
  const sources = {};
  let reading = false;
  let readError;
  for (const [key, entry] of Object.entries(documents)) {
    const selection = entry.selection;
    if (!selection || (localOnly && !selection.supported)) continue;

    if (selection.error) {
      readError ??= selection.error;
    } else if (selection.text === undefined) {
      reading = true;
    } else if (selection.supported) {
      const text = entry.editor.value;
      // Preserve the line endings of an untouched BPMN upload for Lambda.
      const useUpload = !localOnly && key === 'bpmn' && text === selection.initialEditorValue;
      sources[key] = useUpload ? selection.text : text;
    } else {
      sources[key] = selection.text;
    }
  }
  return { sources, reading, readError };
}

function scheduleCheck(delay = 0) {
  revision += 1;
  clearTimeout(debounce);
  pending = undefined;
  renderChecks();
  sourceChanges.dispatchEvent(new Event('change'));

  if (delay) debounce = setTimeout(queueCheck, delay);
  else queueCheck();
}

function queueCheck() {
  const { sources, reading } = collectSources(true);
  if (reading || !Object.keys(sources).length) return;
  pending = { id: revision, sources };
  runPendingCheck();
}

function runPendingCheck() {
  if (inFlight || !pending || checkerFailure) return;

  try {
    worker ??= startWorker();
    inFlight = pending;
    pending = undefined;
    checkTimeout = setTimeout(() => checkerFailed('The local checker timed out.'), CHECK_TIMEOUT_MS);
    worker.postMessage(inFlight);
  } catch {
    checkerFailed('The local checker could not start.');
  }
}

function startWorker() {
  const instance = new Worker(new URL('./checker-worker.mjs', document.baseURI), { type: 'module' });
  instance.addEventListener('message', ({ data }) => {
    if (instance !== worker || data.id !== inFlight?.id) return;
    const completed = inFlight;
    clearTimeout(checkTimeout);
    inFlight = undefined;
    if (data.error) {
      checkerFailed(data.error.phase === 'startup'
        ? 'The local checker could not load.'
        : 'The local checker could not finish.');
      return;
    }
    if (completed.id === revision) renderChecks(data.documents, completed.sources);
    runPendingCheck();
  });
  instance.addEventListener('error', (event) => {
    if (instance !== worker) return;
    event.preventDefault();
    checkerFailed('The local checker stopped unexpectedly.');
  });
  instance.addEventListener('messageerror', () => {
    if (instance === worker) checkerFailed('The local checker returned an unreadable result.');
  });
  return instance;
}

function checkerFailed(message) {
  clearTimeout(checkTimeout);
  worker?.terminate();
  worker = undefined;
  inFlight = undefined;
  checkerFailure = message;
  renderChecks();
}

byId('retryChecker').addEventListener('click', () => {
  checkerFailure = undefined;
  scheduleCheck();
});

function configureHighlights(editor) {
  const layer = document.createElement('div');
  const content = document.createElement('div');
  const mirror = document.createTextNode('');
  layer.className = 'editor-highlight-layer';
  layer.setAttribute('aria-hidden', 'true');
  content.className = 'editor-highlight-content';
  layer.append(content);
  editor.before(layer);

  let diagnostics = [];
  const range = document.createRange();
  function syncScroll() {
    content.style.transform = `translate(${-editor.scrollLeft}px, ${-editor.scrollTop}px)`;
  }

  function paint() {
    content.replaceChildren(mirror);
    if (!diagnostics.length || !editor.clientWidth) return;

    layer.style.width = `${editor.clientWidth}px`;
    layer.style.height = `${editor.clientHeight}px`;
    const origin = content.getBoundingClientRect();
    const marks = document.createDocumentFragment();

    // Measure the uninterrupted text so marks do not affect wrapping or shaping.
    for (const { start, end } of diagnostics) {
      range.setStart(mirror, start);
      range.setEnd(mirror, end);
      for (const rect of range.getClientRects()) {
        if (!rect.height) continue;
        const point = start === end || rect.width === 0;
        const mark = document.createElement('span');
        mark.className = point ? 'editor-error-mark editor-error-point' : 'editor-error-mark';
        mark.style.left = `${rect.left - origin.left}px`;
        mark.style.top = `${rect.top - origin.top}px`;
        mark.style.width = `${point ? 2 : rect.width}px`;
        mark.style.height = `${rect.height}px`;
        marks.append(mark);
      }
    }
    content.append(marks);
    syncScroll();
  }

  editor.addEventListener('scroll', syncScroll);
  new ResizeObserver(paint).observe(editor);
  return (source = '', results = []) => {
    diagnostics = results.flatMap(({ range }) => range ? [range] : []);
    // Keep the final empty line measurable for end-of-file diagnostics.
    mirror.data = diagnostics.length ? source + '\u200b' : '';
    paint();
  };
}

function renderChecks(results = {}, sources = {}) {
  const hasSupportedSelection = Object.values(documents).some((entry) => entry.selection?.supported);
  byId('checkerMessage').hidden = !checkerFailure || !hasSupportedSelection;
  byId('checkerStatus').textContent = checkerFailure ?? '';

  for (const [key, entry] of Object.entries(documents)) {
    const { diagnostics, selection } = entry;
    const result = results[key];
    diagnostics.replaceChildren();
    entry.highlight(sources[key], result?.diagnostics);
    if (!selection) continue;
    if (selection.error) addStatus(diagnostics, selection.error);
    else if (!selection.supported) addStatus(diagnostics, 'Legacy format available for verification.');
    else if (result) renderResult(entry, result, sources[key]);
    else if (selection.text === undefined) addStatus(diagnostics, 'Reading file…');
    else addStatus(diagnostics, checkerFailure ? 'Local checks unavailable.' : 'Checking locally…');
  }
}

function addStatus(container, text) {
  const message = document.createElement('p');
  message.textContent = text;
  container.append(message);
}

function checkIndicator(label, status) {
  const indicator = document.createElement('span');
  indicator.className = 'check-indicator';
  indicator.title = `${label} ${status}`;
  indicator.setAttribute('role', 'img');
  indicator.setAttribute('aria-label', indicator.title);

  const icon = document.createElement('span');
  icon.className = 'check-icon';
  icon.dataset.status = status;
  icon.setAttribute('aria-hidden', 'true');
  icon.textContent = CHECK_SYMBOLS[status];
  indicator.append(icon, label);
  return indicator;
}

function renderResult(entry, result, text) {
  const statuses = document.createElement('div');
  statuses.className = 'check-statuses';
  statuses.append(
    checkIndicator('Syntax', result.syntax),
    checkIndicator('Typecheck', result.typecheck),
  );
  entry.diagnostics.append(statuses);

  if (result.skipReason === 'invalid_state') {
    addStatus(entry.diagnostics, 'Fix the State file to enable typechecking.');
  } else if (result.skipReason === 'missing_state') {
    const message = documents.state.selection?.error
      ? 'The State file could not be read.'
      : 'Upload a Mermaid State file for typechecking.';
    addStatus(entry.diagnostics, message);
  }

  if (!result.diagnostics.length) return;
  const list = document.createElement('ul');
  for (const diagnostic of result.diagnostics) {
    const item = document.createElement('li');
    item.dataset.code = diagnostic.code;
    if (diagnostic.range) {
      const { start, end } = diagnostic.range;
      const lines = text.slice(0, start).split(/\r\n?|\n/);
      const position = `Line ${lines.length}, column ${lines.at(-1).length + 1}`;
      const location = document.createElement('button');
      location.textContent = position;
      location.type = 'button';
      location.className = 'diagnostic-location';
      location.addEventListener('click', () => {
        entry.editor.focus();
        entry.editor.setSelectionRange(start, end);
      });
      item.append(location, ' ');
    }
    item.append(diagnostic.message.trim());
    list.append(item);
  }
  entry.diagnostics.append(list);
}

function loadMermaid() {
  if (window.mermaid) return Promise.resolve(window.mermaid);
  if (mermaidLoadPromise) return mermaidLoadPromise;

  mermaidLoadPromise = new Promise((resolve, reject) => {
    const script = document.createElement('script');
    const timeout = setTimeout(() => reject(new Error('Loading Mermaid timed out. Check your internet connection.')), 12000);
    script.src = 'https://cdn.jsdelivr.net/npm/mermaid@11.13/dist/mermaid.min.js';
    script.async = true;
    script.onload = () => {
      clearTimeout(timeout);
      if (!window.mermaid) return reject(new Error('Mermaid did not start correctly.'));
      window.mermaid.initialize({ startOnLoad: false });
      resolve(window.mermaid);
    };
    script.onerror = () => {
      clearTimeout(timeout);
      reject(new Error('Could not load Mermaid. Check your internet connection.'));
    };
    document.head.appendChild(script);
  });
  return mermaidLoadPromise;
}

function configurePreviewZoom(preview) {
  const toolbar = preview.previousElementSibling;
  const zoomOut = toolbar.querySelector('[data-zoom="out"]');
  const zoomIn = toolbar.querySelector('[data-zoom="in"]');
  const reset = toolbar.querySelector('[data-zoom="reset"]');
  const level = toolbar.querySelector('.zoom-level');
  let percent = 100;

  function refresh() {
    const svg = preview.querySelector('svg');
    const viewBox = svg?.viewBox?.baseVal;
    const ready = viewBox?.width > 0 && viewBox.height > 0;
    if (ready) {
      svg.style.maxWidth = 'none';
      svg.style.width = `${viewBox.width * percent / 100}px`;
      svg.style.height = `${viewBox.height * percent / 100}px`;
    }

    const label = `${percent}%`;
    if (level.textContent !== label) level.textContent = label;
    zoomOut.disabled = !ready || percent === 50;
    zoomIn.disabled = !ready || percent === 300;
    reset.disabled = !ready || percent === 100;
  }

  zoomOut.addEventListener('click', () => {
    percent = Math.max(50, percent - 25);
    refresh();
  });
  zoomIn.addEventListener('click', () => {
    percent = Math.min(300, percent + 25);
    refresh();
  });
  reset.addEventListener('click', () => {
    percent = 100;
    refresh();
  });
  return refresh;
}

async function renderMermaid(entry, version) {
  const text = entry.editor.value.trim();
  if (!text) {
    entry.preview.textContent = 'Add Mermaid source to see a preview.';
    entry.preview.classList.remove('preview-error');
    entry.refreshZoom();
    return;
  }
  try {
    const mermaid = await loadMermaid();
    if (version !== entry.previewVersion) return;
    const { svg } = await mermaid.render(`${entry.preview.id}-${version}`, text);
    if (version !== entry.previewVersion) return;
    entry.preview.innerHTML = svg;
    entry.preview.classList.remove('preview-error');
  } catch (error) {
    if (version !== entry.previewVersion) return;
    entry.preview.textContent = `Could not render this diagram: ${error.message}`;
    entry.preview.classList.add('preview-error');
  }
  entry.refreshZoom();
}

async function loadBpmnViewer() {
  const base = 'https://cdn.jsdelivr.net/npm/bpmn-js@18.33.1/dist/';
  const script = document.createElement('script');
  script.src = `${base}bpmn-navigated-viewer.production.min.js`;
  const styles = ['diagram-js.css', 'bpmn-js.css'].map((name) => {
    const link = document.createElement('link');
    link.rel = 'stylesheet';
    link.href = `${base}assets/${name}`;
    return link;
  });
  const assets = [...styles, script];
  const loadError = 'Could not load the BPMN viewer. Check your internet connection.';
  let timeout;

  try {
    const loaded = assets.map((asset) => new Promise((resolve, reject) => {
      asset.onload = resolve;
      asset.onerror = () => reject(new Error(loadError));
      document.head.append(asset);
    }));
    const deadline = new Promise((_, reject) => {
      timeout = setTimeout(() => reject(new Error(loadError)), 12_000);
    });
    await Promise.race([Promise.all(loaded), deadline]);
    if (typeof window.BpmnJS !== 'function') throw new Error(loadError);
    return window.BpmnJS;
  } catch (error) {
    for (const asset of assets) asset.remove();
    throw error;
  } finally {
    clearTimeout(timeout);
  }
}

function configureBpmnPreview() {
  const container = byId('bpmnPreview');
  const status = byId('bpmnPreviewStatus');
  const toolbar = byId('bpmnPreviewControls');
  const buttons = toolbar.querySelectorAll('button');
  let viewer;
  let viewerLoad;
  let version = 0;
  let timer;
  let imports = Promise.resolve();

  function display(ready, message = '', error = false) {
    container.setAttribute('aria-hidden', String(!ready));
    status.classList.toggle('preview-error', error);
    status.textContent = message;
    for (const button of buttons) button.disabled = !ready;
  }

  function fit() {
    viewer.get('canvas').zoom('fit-viewport');
  }

  toolbar.querySelector('[data-zoom="in"]').addEventListener('click', () => viewer.get('zoomScroll').stepZoom(1));
  toolbar.querySelector('[data-zoom="out"]').addEventListener('click', () => viewer.get('zoomScroll').stepZoom(-1));
  toolbar.querySelector('[data-zoom="fit"]').addEventListener('click', fit);

  async function render(xml, requestedVersion) {
    if (requestedVersion !== version) return;
    try {
      viewerLoad ??= loadBpmnViewer().catch((error) => {
        viewerLoad = undefined;
        throw error;
      });
      const Viewer = await viewerLoad;
      if (requestedVersion !== version) return;

      // Keep ordinary wheel scrolling available on the page.
      viewer ??= new Viewer({ container, zoomScroll: { enabled: false } });
      await viewer.importXML(xml);
      if (requestedVersion !== version) return;
      fit();
      display(true);
    } catch (error) {
      if (requestedVersion !== version) return;
      const message = error.message === 'no diagram to display'
        ? 'This file needs BPMN diagram layout data (BPMN DI) to show a preview.'
        : `Could not render the BPMN preview. ${error.message}`;
      display(false, message, true);
    }
  }

  return (xml, delay = 0) => {
    const requestedVersion = ++version;
    clearTimeout(timer);
    if (!xml?.trim()) {
      display(false, xml === undefined ? '' : 'Add BPMN XML to see a preview.');
      return;
    }

    display(false, 'Rendering BPMN preview…');
    // importXML changes the viewer's canvas, so let the previous import finish first.
    const enqueue = () => {
      imports = imports.then(() => render(xml, requestedVersion));
    };
    if (delay) timer = setTimeout(enqueue, delay);
    else enqueue();
  };
}

for (const [key, entry] of Object.entries(documents)) {
  const input = byId(`${key}Data`);
  entry.diagnostics = byId(`${key}Diagnostics`);
  const uploadCard = entry.diagnostics.parentElement;
  const sourceField = entry.editor.parentElement;
  const updateBpmnPreview = key === 'bpmn' ? configureBpmnPreview() : undefined;
  entry.highlight = configureHighlights(entry.editor);
  if (entry.preview) {
    entry.previewVersion = 0;
    entry.refreshZoom = configurePreviewZoom(entry.preview);
  }

  input.addEventListener('change', async () => {
    const file = input.files[0];
    const selection = file ? { supported: key === 'bpmn' || /\.mmd$/i.test(file.name) } : undefined;
    entry.selection = selection;
    updateBpmnPreview?.();

    if (entry.preview) {
      entry.previewVersion += 1;
      clearTimeout(entry.previewTimeout);
      entry.preview.replaceChildren();
      entry.preview.classList.remove('preview-error');
      entry.refreshZoom();
    }
    entry.editor.value = '';
    entry.card.hidden = true;
    uploadCard.append(entry.diagnostics);
    scheduleCheck();
    if (!file) return;

    try {
      selection.text = await file.text();
    } catch {
      selection.error = `Could not read ${file.name}. Choose the file again.`;
    }
    if (selection !== entry.selection) return;

    if (selection.supported && !selection.error) {
      entry.editor.value = selection.text;
      if (key === 'bpmn') selection.initialEditorValue = entry.editor.value;
      sourceField.after(entry.diagnostics);
      entry.card.hidden = false;
      if (entry.preview) renderMermaid(entry, entry.previewVersion);
      updateBpmnPreview?.(entry.editor.value);
    }
    if (selection.supported || selection.error) scheduleCheck();
    else sourceChanges.dispatchEvent(new Event('change'));
  });

  entry.editor.addEventListener('input', () => {
    updateBpmnPreview?.(entry.editor.value, EDIT_DELAY_MS);
    if (entry.preview) {
      const version = ++entry.previewVersion;
      clearTimeout(entry.previewTimeout);
      entry.previewTimeout = setTimeout(() => renderMermaid(entry, version), EDIT_DELAY_MS);
    }
    scheduleCheck(EDIT_DELAY_MS);
  });
}

async function verificationSources() {
  while (true) {
    const { sources, reading, readError } = collectSources(false);
    if (readError) throw new Error(readError);
    if (!reading) {
      if (Object.keys(sources).length !== 3) throw new Error('Choose all three files.');
      return sources;
    }
    await new Promise((resolve) => sourceChanges.addEventListener('change', resolve, { once: true }));
  }
}

function populateSpinReport(report) {
  byId('spinReport').textContent = report || '';
  byId('spinReport').hidden = false;
  byId('promelaLink').hidden = false;
}

const savedReport = localStorage.getItem('spinReport');
if (savedReport) populateSpinReport(savedReport);

byId('lambdaForm').addEventListener('submit', async (event) => {
  event.preventDefault();
  const statusContainer = byId('statusContainer');
  const submitButton = byId('submitButton');
  const lambdaUrl = 'https://iatjgvm4gt75bw4qwbz7l3bihq0irdns.lambda-url.us-east-1.on.aws/';

  statusContainer.textContent = 'Running verification…';
  statusContainer.dataset.state = 'loading';
  submitButton.disabled = true;
  submitButton.innerHTML = '<span aria-hidden="true">⏳</span> Verifying…';
  byId('spinReport').hidden = true;
  byId('promelaLink').hidden = true;

  try {
    const payload = await verificationSources();
    const response = await fetch(lambdaUrl, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify(payload),
    });

    if (!response.ok) {
      let detail = `HTTP ${response.status}`;
      try {
        const body = await response.json();
        if (body.error) detail = body.error;
      } catch (_) { /* Keep the HTTP status when the response is not JSON. */ }
      throw new Error(detail);
    }

    const result = await response.json();
    const report = result.spin_report || '';
    populateSpinReport(report);
    if (result.promela !== undefined) localStorage.setItem('promela', result.promela);
    localStorage.setItem('spinReport', report);
    statusContainer.textContent = 'Verification complete. Your report is below.';
    statusContainer.dataset.state = 'success';
  } catch (error) {
    console.error('Error calling Lambda:', error);
    statusContainer.textContent = `We couldn’t complete the verification: ${error.message}`;
    statusContainer.dataset.state = 'error';
  } finally {
    submitButton.disabled = false;
    submitButton.innerHTML = '<span aria-hidden="true">▶</span> Run verification';
  }
});
