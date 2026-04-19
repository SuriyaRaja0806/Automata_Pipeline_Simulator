
/* ===== js/regexParser.js ===== */
/**
 * regexParser.js
 * ──────────────
 * Converts a regular expression string into a postfix (RPN) representation
 * using a modified shunting-yard algorithm.
 *
 * Supported operators:
 *   |   – union (alternation)       precedence 1
 *   ·   – implicit concatenation    precedence 2
 *   *   – Kleene star               precedence 3  (right-unary)
 *   +   – one-or-more               precedence 3  (right-unary)
 *   ?   – optional                  precedence 3  (right-unary)
 *   ( ) – grouping
 */

'use strict';

/* ── helpers ── */
const OPERATORS = new Set(['|', '·', '*', '+', '?']);
const PRECEDENCE = { '|': 1, '·': 2, '*': 3, '+': 3, '?': 3 };
const RIGHT_ASSOC = new Set(['*', '+', '?']);       // unary postfix
const UNARY_POST  = new Set(['*', '+', '?']);        // take left operand

/**
 * Returns true when a concatenation dot should be inserted between
 * the character at position i and i+1 in the explicit-concat string.
 * Rule: insert '·' when the right operand can START a term
 *       and the left operand can END a term.
 */
function needsConcat(left, right) {
  const leftEnds  = (left  !== '(' && left  !== '|');
  const rightStart= (right !== ')' && right !== '|' && right !== '*' &&
                     right !== '+' && right !== '?');
  return leftEnds && rightStart;
}

/**
 * insertConcatOperator(regex)
 * Inserts explicit '·' concatenation operators into a regex string.
 */
function insertConcatOperator(regex) {
  let result = '';
  for (let i = 0; i < regex.length; i++) {
    const c = regex[i];
    result += c;
    if (i + 1 < regex.length) {
      const next = regex[i + 1];
      if (needsConcat(c, next)) result += '·';
    }
  }
  return result;
}

/**
 * regexToPostfix(regex)
 * Converts infix regex string → postfix array of tokens using shunting-yard.
 * Returns { postfix: string[], explicit: string } or throws on error.
 */
function regexToPostfix(regex) {
  if (!regex || regex.trim() === '')
    throw new Error('Empty regular expression.');

  // Basic validation – balanced parentheses
  let depth = 0;
  for (const c of regex) {
    if (c === '(') depth++;
    else if (c === ')') depth--;
    if (depth < 0) throw new Error('Unbalanced parentheses: unexpected ")"');
  }
  if (depth !== 0) throw new Error('Unbalanced parentheses: unclosed "("');

  // Insert explicit concatenation
  const explicit = insertConcatOperator(regex);

  // Shunting-yard
  const output = [];   // postfix token queue
  const ops    = [];   // operator stack

  const peek    = () => ops[ops.length - 1];
  const popOps  = () => output.push(ops.pop());

  for (const token of explicit) {
    if (token === '(') {
      ops.push(token);
    } else if (token === ')') {
      while (peek() !== '(') {
        if (ops.length === 0) throw new Error('Mismatched parentheses.');
        popOps();
      }
      ops.pop(); // discard '('
    } else if (OPERATORS.has(token)) {
      while (
        ops.length > 0 &&
        peek() !== '(' &&
        OPERATORS.has(peek()) &&
        (PRECEDENCE[peek()] > PRECEDENCE[token] ||
          (PRECEDENCE[peek()] === PRECEDENCE[token] && !RIGHT_ASSOC.has(token)))
      ) {
        popOps();
      }
      ops.push(token);
    } else {
      // Literal character (operand)
      output.push(token);
    }
  }
  while (ops.length > 0) {
    if (peek() === '(') throw new Error('Mismatched parentheses.');
    popOps();
  }

  return { postfix: output, explicit };
}

/**
 * getAlphabet(postfix)
 * Extracts the input alphabet Σ from a postfix token array
 * (everything that is not an operator).
 */
function getAlphabet(postfix) {
  const alpha = new Set();
  for (const t of postfix) {
    if (!OPERATORS.has(t)) alpha.add(t);
  }
  return [...alpha].sort();
}


/* ===== js/nfa.js ===== */
/**
 * nfa.js
 * ──────
 * Thompson Construction: converts a postfix regex into an ε-NFA.
 *
 * Data structures:
 *   NFA state  = { id: number, accept: boolean }
 *   NFA        = { states, start, accept, transitions }
 *     transitions: Map< stateId → Map< symbol|'ε' → Set<stateId> > >
 */

'use strict';

/* ── State factory ── */
let _stateCounter = 0;
function resetCounter() { _stateCounter = 0; }
function newState(accept = false) {
  return { id: _stateCounter++, accept };
}

/* ── Transition helpers ── */
function addTrans(trans, from, symbol, to) {
  if (!trans.has(from)) trans.set(from, new Map());
  const t = trans.get(from);
  if (!t.has(symbol)) t.set(symbol, new Set());
  t.get(symbol).add(to);
}

function mergeTrans(base, extra) {
  for (const [from, symMap] of extra) {
    for (const [sym, targets] of symMap) {
      for (const to of targets) addTrans(base, from, sym, to);
    }
  }
}

/* ── Fragment = mini NFA with one start and one accept ── */
function fragment(start, accept, transitions) {
  return { start, accept, transitions };
}

/* ── Thompson primitives ── */

/** Single character / symbol literal */
function literalNFA(sym) {
  const s0 = newState();
  const s1 = newState(true);
  const t  = new Map();
  addTrans(t, s0.id, sym, s1.id);
  return fragment(s0, s1, t);
}

/** Epsilon fragment (ε-transition from start to accept) */
function epsilonNFA() {
  const s0 = newState();
  const s1 = newState(true);
  const t  = new Map();
  addTrans(t, s0.id, 'ε', s1.id);
  return fragment(s0, s1, t);
}

/** Union: A | B */
function unionNFA(A, B) {
  const start  = newState();
  const accept = newState(true);
  const t      = new Map();
  mergeTrans(t, A.transitions);
  mergeTrans(t, B.transitions);
  // ε from new start to both sub-starts
  addTrans(t, start.id,    'ε', A.start.id);
  addTrans(t, start.id,    'ε', B.start.id);
  // ε from both sub-accepts to new accept
  A.accept.accept = false;
  B.accept.accept = false;
  addTrans(t, A.accept.id, 'ε', accept.id);
  addTrans(t, B.accept.id, 'ε', accept.id);
  return fragment(start, accept, t);
}

/** Concatenation: A · B */
function concatNFA(A, B) {
  const t = new Map();
  mergeTrans(t, A.transitions);
  mergeTrans(t, B.transitions);
  // ε from A's accept to B's start
  A.accept.accept = false;
  addTrans(t, A.accept.id, 'ε', B.start.id);
  return fragment(A.start, B.accept, t);
}

/** Kleene star: A* */
function starNFA(A) {
  const start  = newState();
  const accept = newState(true);
  const t      = new Map();
  mergeTrans(t, A.transitions);
  A.accept.accept = false;
  addTrans(t, start.id,    'ε', A.start.id);
  addTrans(t, start.id,    'ε', accept.id);   // zero times
  addTrans(t, A.accept.id, 'ε', A.start.id);  // loop back
  addTrans(t, A.accept.id, 'ε', accept.id);
  return fragment(start, accept, t);
}

/** One-or-more: A+ (= A·A*) */
function plusNFA(A) {
  // Clone A by rebuilding - instead we'll simply use concat(A, star(A))
  // But we need a fresh copy of A's structure.  We handle this in the main
  // builder by constructing A twice from the stack (caller pops once).
  // Actually Thompson treats A+ as A·(A*) — we need the fragment twice.
  // The stack holds the fragment; we create the star part separately.
  const star = starNFA_copy(A);
  return concatNFA(A, star);
}

/**
 * Create a "star" wrapper around existing fragment without re-using same states.
 * For plus we need an independent copy of the loop.
 */
function starNFA_copy(A) {
  // A+ = A · A*  but we must not re-use A's states twice.
  // Since we already consumed A from the stack, we build star differently:
  // start→A.start ε, A.accept→A.start ε (loop), A.accept→accept ε, start→accept ε
  const start  = newState();
  const accept = newState(true);
  const t      = new Map();
  mergeTrans(t, A.transitions);
  // for A+: do NOT add start→accept (must occur at least once)
  addTrans(t, start.id,    'ε', A.start.id);
  addTrans(t, A.accept.id, 'ε', A.start.id);
  addTrans(t, A.accept.id, 'ε', accept.id);
  A.accept.accept = false;
  return fragment(start, accept, t);
}

/** Optional: A? (= A | ε) */
function optionalNFA(A) {
  const start  = newState();
  const accept = newState(true);
  const t      = new Map();
  mergeTrans(t, A.transitions);
  A.accept.accept = false;
  addTrans(t, start.id,    'ε', A.start.id);
  addTrans(t, start.id,    'ε', accept.id);   // skip
  addTrans(t, A.accept.id, 'ε', accept.id);
  return fragment(start, accept, t);
}

/* ── Main Thompson Construction ── */

/**
 * thompsonConstruction(postfix)
 * @param {string[]} postfix – token array from regexToPostfix()
 * @returns {object} NFA descriptor:
 *   { states: Map<id→{id,accept}>, start: id, accept: id, transitions: Map }
 */
function thompsonConstruction(postfix) {
  resetCounter();
  const stack = [];

  const pop  = () => { if (!stack.length) throw new Error('Invalid regex (stack underflow).'); return stack.pop(); };
  const push = (f)  => stack.push(f);

  for (const token of postfix) {
    switch (token) {
      case '·': {
        const B = pop(), A = pop();
        push(concatNFA(A, B));
        break;
      }
      case '|': {
        const B = pop(), A = pop();
        push(unionNFA(A, B));
        break;
      }
      case '*': {
        const A = pop();
        push(starNFA(A));
        break;
      }
      case '+': {
        // A+: need the inner automaton once then loop.
        // We rebuild by cloning states from A's fragment.
        const A = pop();
        push(buildPlus(A));
        break;
      }
      case '?': {
        const A = pop();
        push(optionalNFA(A));
        break;
      }
      default: {
        push(literalNFA(token));
        break;
      }
    }
  }

  if (stack.length !== 1) throw new Error('Invalid regex (leftover operands).');
  const nfa = stack[0];
  nfa.accept.accept = true;

  // Collect all states
  const states = new Map();
  collectStates(nfa.transitions, nfa.start.id, nfa.accept.id, states);

  return {
    states,
    start:       nfa.start.id,
    accept:      nfa.accept.id,
    transitions: nfa.transitions
  };
}

/** A+ implemented by duplicate-and-stitch via fresh states */
function buildPlus(A) {
  // Build a star fragment using fresh states that mirror A.
  // Strategy: keep A as the "must execute once" part; create a star wrapper.
  const start2  = newState();
  const accept2 = newState(true);
  const t       = new Map();
  mergeTrans(t, A.transitions);
  A.accept.accept = false;
  // plus: start2 → A.start (must go through A at least once)
  addTrans(t, start2.id,    'ε', A.start.id);
  addTrans(t, A.accept.id,  'ε', A.start.id);   // loop back
  addTrans(t, A.accept.id,  'ε', accept2.id);   // exit
  return fragment(start2, accept2, t);
}

/**
 * Traverse transitions to collect all state objects.
 * We also mark start / accept.
 */
function collectStates(trans, startId, acceptId, stateMap) {
  // Ensure start and accept exist
  if (!stateMap.has(startId))  stateMap.set(startId,  { id: startId,  accept: startId === acceptId });
  if (!stateMap.has(acceptId)) stateMap.set(acceptId, { id: acceptId, accept: true });
  stateMap.get(acceptId).accept = true;

  for (const [from, symMap] of trans) {
    if (!stateMap.has(from)) stateMap.set(from, { id: from, accept: from === acceptId });
    for (const [, targets] of symMap) {
      for (const to of targets) {
        if (!stateMap.has(to)) stateMap.set(to, { id: to, accept: to === acceptId });
      }
    }
  }
}

/* ── ε-closure ── */

/**
 * epsilonClosure(stateIds, transitions)
 * Returns Set of all states reachable from stateIds via ε-transitions.
 */
function epsilonClosure(stateIds, transitions) {
  const closure = new Set(stateIds);
  const worklist = [...stateIds];
  while (worklist.length) {
    const s = worklist.pop();
    const symMap = transitions.get(s);
    if (!symMap) continue;
    const eps = symMap.get('ε');
    if (!eps) continue;
    for (const t of eps) {
      if (!closure.has(t)) { closure.add(t); worklist.push(t); }
    }
  }
  return closure;
}

/**
 * move(stateIds, symbol, transitions)
 * Returns Set of states reachable from stateIds on the given symbol.
 */
function nfaMove(stateIds, symbol, transitions) {
  const result = new Set();
  for (const s of stateIds) {
    const symMap = transitions.get(s);
    if (!symMap) continue;
    const targets = symMap.get(symbol);
    if (targets) for (const t of targets) result.add(t);
  }
  return result;
}

/* ── Rendering helper: build vis.js dataset from NFA ── */

/**
 * nfaToVisData(nfa)
 * Returns { nodes, edges } for vis.js Network.
 */
function nfaToVisData(nfa) {
  const nodes = [];
  const edges = [];

  for (const [id, state] of nfa.states) {
    const isStart  = id === nfa.start;
    const isAccept = state.accept;
    nodes.push({
      id,
      label: `q${id}`,
      shape: isAccept ? 'ellipse' : 'ellipse',
      borderWidth: isAccept ? 3 : 1,
      color: {
        background: isStart && isAccept ? '#064e3b' :
                    isStart             ? '#1a2e1a' :
                    isAccept            ? '#1e3a5f' : '#181d2e',
        border:     isStart && isAccept ? '#34d399' :
                    isStart             ? '#22c55e' :
                    isAccept            ? '#60a5fa' : '#2e3755',
        highlight:  { background: '#312e81', border: '#818cf8' }
      },
      font:  { color: isStart ? '#4ade80' : isAccept ? '#93c5fd' : '#94a3b8', size: 13, face: 'Space Mono' },
      title: (isStart ? '▶ Start ' : '') + (isAccept ? '✓ Accept' : ''),
    });
  }

  // Collect edges – merge parallel labels
  const edgeMap = new Map();
  for (const [from, symMap] of nfa.transitions) {
    for (const [sym, targets] of symMap) {
      for (const to of targets) {
        const key = `${from}→${to}`;
        if (!edgeMap.has(key)) edgeMap.set(key, { from, to, labels: [] });
        edgeMap.get(key).labels.push(sym === 'ε' ? 'ε' : sym);
      }
    }
  }
  let eid = 0;
  for (const { from, to, labels } of edgeMap.values()) {
    const label = labels.join(',');
    const isEps = labels.every(l => l === 'ε');
    edges.push({
      id: eid++,
      from, to,
      label,
      arrows: 'to',
      color:  { color: isEps ? '#4b5563' : '#5f7fff', highlight: '#818cf8' },
      font:   { color: isEps ? '#6b7280' : '#a5b4fc', size: 12, face: 'Space Mono', align: 'middle' },
      smooth: { type: from === to ? 'curvedCW' : 'curvedCW', roundness: from === to ? 0.5 : 0.15 },
      dashes: isEps,
    });
  }

  // Add invisible start arrow
  nodes.push({ id: '__start__', label: '', shape: 'dot', size: 1, color: { background: 'transparent', border: 'transparent' } });
  edges.push({ id: eid++, from: '__start__', to: nfa.start, arrows: 'to', color: { color: '#22c55e' }, label: 'start', font: { color: '#22c55e', size: 11, face: 'Space Mono' } });

  return { nodes, edges };
}

/* ── Transition table HTML ── */
function nfaTransitionTableHTML(nfa, alphabet) {
  const syms = ['ε', ...alphabet];
  let html = '<table><thead><tr><th>State</th>';
  for (const s of syms) html += `<th>${s === 'ε' ? 'ε' : s}</th>`;
  html += '</tr></thead><tbody>';

  const sorted = [...nfa.states.keys()].sort((a, b) => a - b);
  for (const id of sorted) {
    const st = nfa.states.get(id);
    const isStart  = id === nfa.start;
    const isAccept = st.accept;
    let cls = isStart && isAccept ? 'both' : isStart ? 'start' : isAccept ? 'accept' : '';
    html += `<tr><td class="${cls}">${isStart ? '▶ ' : ''}q${id}${isAccept ? ' ✓' : ''}</td>`;
    const symMap = nfa.transitions.get(id) || new Map();
    for (const sym of syms) {
      const targets = symMap.get(sym);
      if (targets && targets.size)
        html += `<td>{${[...targets].map(t => 'q' + t).join(',')}}</td>`;
      else
        html += `<td class="dead">—</td>`;
    }
    html += '</tr>';
  }
  html += '</tbody></table>';
  return html;
}


/* ===== js/dfa.js ===== */
/**
 * dfa.js
 * ──────
 * Subset Construction: converts an ε-NFA into an equivalent DFA.
 *
 * Data structures:
 *   DFA state  = { id: string (subset key), nfaStates: Set, accept: boolean }
 *   DFA        = { states: Map, start: string, alphabet: string[], transitions: Map }
 *     transitions: Map< stateId → Map< symbol → stateId > >
 *
 * Also exports ε-closure display information for the UI.
 */

'use strict';

/**
 * subsetConstruction(nfa, alphabet)
 * @param {object} nfa      – result from thompsonConstruction()
 * @param {string[]} alphabet
 * @returns {object} DFA descriptor + closureLog for display
 */
function subsetConstruction(nfa, alphabet) {
  const { transitions: nfaTrans, start: nfaStart, states: nfaStates } = nfa;
  const nfaAccept = [...nfaStates.values()].filter(s => s.accept).map(s => s.id);

  // ε-closure of the NFA start state
  const startClosure = epsilonClosure([nfaStart], nfaTrans);
  const startKey     = setKey(startClosure);

  // DFA state map: key → { id(key), nfaStates(Set), accept }
  const dfaStates = new Map();
  // DFA transitions: key → { symbol → key }
  const dfaTrans  = new Map();

  const closureLog = [];  // for UI display

  const worklist   = [startClosure];
  const visited    = new Set([startKey]);

  function makeState(subset) {
    const key    = setKey(subset);
    const accept = nfaAccept.some(a => subset.has(a));
    dfaStates.set(key, { id: key, nfaStates: new Set(subset), accept });
    return key;
  }

  makeState(startClosure);

  while (worklist.length) {
    const current   = worklist.pop();
    const currentKey = setKey(current);

    if (!dfaTrans.has(currentKey)) dfaTrans.set(currentKey, new Map());
    const row = dfaTrans.get(currentKey);

    for (const sym of alphabet) {
      // move on sym
      const moved   = nfaMove(current, sym, nfaTrans);
      const closure = epsilonClosure([...moved], nfaTrans);
      const nextKey = setKey(closure);

      if (closure.size === 0) {
        // dead / trap state
        row.set(sym, '__dead__');
        continue;
      }

      row.set(sym, nextKey);

      closureLog.push({
        from:    currentKey,
        symbol:  sym,
        moved:   [...moved].sort((a,b) => a-b),
        closure: [...closure].sort((a,b) => a-b),
        to:      nextKey
      });

      if (!visited.has(nextKey)) {
        visited.add(nextKey);
        makeState(closure);
        worklist.push(closure);
      }
    }
  }

  // Add dead/trap state if referenced
  let hasDead = false;
  for (const row of dfaTrans.values()) {
    for (const v of row.values()) {
      if (v === '__dead__') { hasDead = true; break; }
    }
    if (hasDead) break;
  }
  if (hasDead) {
    dfaStates.set('__dead__', { id: '__dead__', nfaStates: new Set(), accept: false });
    const deadRow = new Map();
    for (const sym of alphabet) deadRow.set(sym, '__dead__');
    dfaTrans.set('__dead__', deadRow);
  }

  return {
    states:      dfaStates,
    start:       startKey,
    alphabet,
    transitions: dfaTrans,
    closureLog
  };
}

/* ── Key for a set of state ids ── */
function setKey(set) {
  return [...set].sort((a, b) => a - b).join(',') || '∅';
}

/* ── Short name for DFA state (for display) ── */
function dfaStateLabel(key, startKey, index) {
  if (key === '__dead__') return 'T';
  return 'D' + index;
}

/**
 * buildDFAIndex(dfa)
 * Assigns short sequential names (D0, D1, …) to DFA states.
 * Returns Map<key → label>.
 */
function buildDFAIndex(dfa) {
  const idx = new Map();
  let i = 0;
  // start state first
  idx.set(dfa.start, 'D' + i++);
  for (const key of dfa.states.keys()) {
    if (key !== dfa.start && key !== '__dead__') idx.set(key, 'D' + i++);
  }
  if (dfa.states.has('__dead__')) idx.set('__dead__', 'T');
  return idx;
}

/* ── vis.js data for DFA ── */
function dfaToVisData(dfa, idx) {
  const nodes = [];
  const edges = [];

  for (const [key, state] of dfa.states) {
    const label    = idx.get(key) || key;
    const isStart  = key === dfa.start;
    const isAccept = state.accept;
    const isDead   = key === '__dead__';
    nodes.push({
      id:    key,
      label: label,
      shape: 'ellipse',
      borderWidth: isAccept ? 3 : 1,
      color: {
        background: isDead   ? '#1c1c1c' :
                    isStart && isAccept ? '#064e3b' :
                    isStart             ? '#1a2e1a' :
                    isAccept            ? '#1e3a5f' : '#181d2e',
        border:     isDead   ? '#374151' :
                    isStart && isAccept ? '#34d399' :
                    isStart             ? '#22c55e' :
                    isAccept            ? '#60a5fa' : '#2e3755',
        highlight:  { background: '#312e81', border: '#818cf8' }
      },
      font:  {
        color: isDead ? '#4b5563' : isStart ? '#4ade80' : isAccept ? '#93c5fd' : '#94a3b8',
        size: 13, face: 'Space Mono'
      },
      title: `NFA states: {${key}}\n${isStart ? '▶ Start ' : ''}${isAccept ? '✓ Accept' : ''}`,
    });
  }

  // Collect and merge edges
  const edgeMap = new Map();
  for (const [from, row] of dfa.transitions) {
    for (const [sym, to] of row) {
      const k = `${from}→${to}`;
      if (!edgeMap.has(k)) edgeMap.set(k, { from, to, syms: [] });
      edgeMap.get(k).syms.push(sym);
    }
  }
  let eid = 0;
  for (const { from, to, syms } of edgeMap.values()) {
    const isDead = to === '__dead__';
    edges.push({
      id:    eid++,
      from, to,
      label: syms.join(','),
      arrows: 'to',
      color: { color: isDead ? '#374151' : '#5f7fff', highlight: '#818cf8' },
      font:  { color: isDead ? '#6b7280' : '#a5b4fc', size: 12, face: 'Space Mono', align: 'middle' },
      smooth: { type: 'curvedCW', roundness: from === to ? 0.5 : 0.15 },
    });
  }

  // start arrow
  nodes.push({ id: '__dfa_start__', label: '', shape: 'dot', size: 1, color: { background: 'transparent', border: 'transparent' } });
  edges.push({ id: eid++, from: '__dfa_start__', to: dfa.start, arrows: 'to', color: { color: '#22c55e' }, label: 'start', font: { color: '#22c55e', size: 11, face: 'Space Mono' } });

  return { nodes, edges };
}

/* ── DFA transition table HTML ── */
function dfaTransitionTableHTML(dfa, idx) {
  const { alphabet, transitions, states, start } = dfa;
  let html = '<table><thead><tr><th>State</th>';
  for (const s of alphabet) html += `<th>${s}</th>`;
  html += '</tr></thead><tbody>';

  const sorted = [start, ...[...states.keys()].filter(k => k !== start && k !== '__dead__'), ...( states.has('__dead__') ? ['__dead__'] : [])];
  for (const key of sorted) {
    const st       = states.get(key);
    const label    = idx.get(key) || key;
    const isStart  = key === start;
    const isAccept = st.accept;
    const isDead   = key === '__dead__';
    let cls = isDead ? 'dead' : isStart && isAccept ? 'both' : isStart ? 'start' : isAccept ? 'accept' : '';
    html += `<tr><td class="${cls}">${isStart ? '▶ ' : ''}${label}${isAccept ? ' ✓' : ''}</td>`;
    const row = transitions.get(key) || new Map();
    for (const sym of alphabet) {
      const toKey = row.get(sym);
      const toLabel = toKey ? (idx.get(toKey) || toKey) : '—';
      html += `<td class="${toKey === '__dead__' ? 'dead' : ''}">${toLabel}</td>`;
    }
    html += '</tr>';
  }
  html += '</tbody></table>';
  return html;
}

/* ── Closure log HTML ── */
function closureLogHTML(log, idx) {
  if (!log.length) return '<p style="color:var(--text3);font-family:var(--mono);font-size:0.78rem">No transitions computed.</p>';
  let html = '';
  for (const entry of log) {
    const fromLabel = idx.get(entry.from) || entry.from;
    const toLabel   = idx.get(entry.to)   || entry.to;
    html += `<div class="closure-item">
      <span class="lhs">δ(${fromLabel}, ${entry.symbol})</span>
      <span class="rhs">
        move = {${entry.moved.map(s => 'q' + s).join(',') || '∅'}} &nbsp;→&nbsp;
        ε-closure = {${entry.closure.map(s => 'q' + s).join(',')}} &nbsp;=&nbsp;
        <strong style="color:var(--accent2)">${toLabel}</strong>
      </span>
    </div>`;
  }
  return html;
}


/* ===== js/minimize.js ===== */
/**
 * minimize.js
 * ───────────
 * DFA Minimization via the Table-Filling (Myhill-Nerode) method.
 *
 * Algorithm:
 *   1. Remove unreachable states.
 *   2. Mark all pairs (accept, non-accept) as distinguishable.
 *   3. Iteratively mark pairs (p, q) distinguishable if any symbol leads
 *      to an already-distinguished pair.
 *   4. Merge remaining unmarked (equivalent) pairs.
 *   5. Rebuild the minimized DFA.
 */

'use strict';

/**
 * minimizeDFA(dfa, idx)
 * @param {object}   dfa – result from subsetConstruction()
 * @param {Map}      idx – label map from buildDFAIndex()
 * @returns {object} minDFA + steps log
 */
function minimizeDFA(dfa, idx) {
  const { states, start, alphabet, transitions } = dfa;

  /* ── Step 1: Reachable states ── */
  const reachable = findReachable(start, transitions);
  // Filter to reachable only
  const reachStates = new Map([...states].filter(([k]) => reachable.has(k)));
  const reachTrans  = new Map([...transitions].filter(([k]) => reachable.has(k)));
  const stateList   = [...reachStates.keys()];

  /* ── Step 2 & 3: Table-filling ── */
  // distinguished[i][j] = true means pair (stateList[i], stateList[j]) is distinguishable
  const n = stateList.length;
  // Use a 2D array indexed by positions
  const posOf = new Map(stateList.map((k, i) => [k, i]));

  // Initialize: mark (accept, non-accept) pairs
  const dist = Array.from({ length: n }, () => new Array(n).fill(false));

  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      const si = stateList[i], sj = stateList[j];
      if (reachStates.get(si).accept !== reachStates.get(sj).accept) {
        dist[i][j] = dist[j][i] = true;
      }
    }
  }

  // Iterative marking
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if (dist[i][j]) continue;
        const si = stateList[i], sj = stateList[j];
        for (const sym of alphabet) {
          const ri = (reachTrans.get(si) || new Map()).get(sym);
          const rj = (reachTrans.get(sj) || new Map()).get(sym);
          if (ri === undefined || rj === undefined) continue;
          if (ri === rj) continue;
          const pi = posOf.get(ri), pj = posOf.get(rj);
          if (pi === undefined || pj === undefined) continue;
          const mi = Math.min(pi, pj), mj = Math.max(pi, pj);
          if (dist[mi][mj]) {
            dist[i][j] = dist[j][i] = true;
            changed = true;
            break;
          }
        }
        if (dist[i][j]) break;
      }
    }
  }

  /* ── Step 4: Union-Find to group equivalent states ── */
  const parent = new Map(stateList.map(k => [k, k]));

  function find(x) {
    while (parent.get(x) !== x) {
      parent.set(x, parent.get(parent.get(x)));
      x = parent.get(x);
    }
    return x;
  }
  function union(a, b) {
    const ra = find(a), rb = find(b);
    if (ra !== rb) parent.set(ra, rb);
  }

  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      if (!dist[i][j]) {
        union(stateList[i], stateList[j]);
      }
    }
  }

  /* ── Build equivalence groups ── */
  const groups = new Map();   // root → Set of members
  for (const k of stateList) {
    const root = find(k);
    if (!groups.has(root)) groups.set(root, new Set());
    groups.get(root).add(k);
  }

  /* ── Step 5: Build minimized DFA ── */
  const minStates     = new Map();   // root → { id, accept }
  const minTransitions= new Map();   // root → Map<sym → root>
  const minStart      = find(start);

  for (const [root, members] of groups) {
    const accept = [...members].some(m => reachStates.get(m).accept);
    minStates.set(root, { id: root, nfaStates: new Set(), accept, members });
  }

  for (const [root] of groups) {
    const row    = new Map();
    const srcRow = reachTrans.get(root) || new Map();
    for (const sym of alphabet) {
      const target = srcRow.get(sym);
      if (target !== undefined) row.set(sym, find(target));
      // If no transition, leave undefined (dead state already merged in)
    }
    minTransitions.set(root, row);
  }

  const minDFA = {
    states:      minStates,
    start:       minStart,
    alphabet,
    transitions: minTransitions,
    original_idx: idx
  };

  /* ── Build min-DFA index ── */
  const minIdx = buildMinDFAIndex(minDFA);

  /* ── Steps log ── */
  const stepsLog = buildStepsLog(groups, idx, dist, stateList, posOf);

  return { minDFA, minIdx, stepsLog };
}

/** Reachable states via BFS */
function findReachable(start, transitions) {
  const visited = new Set([start]);
  const queue   = [start];
  while (queue.length) {
    const s   = queue.shift();
    const row = transitions.get(s) || new Map();
    for (const to of row.values()) {
      if (!visited.has(to)) { visited.add(to); queue.push(to); }
    }
  }
  return visited;
}

/** Assign short labels to minimized DFA states */
function buildMinDFAIndex(minDFA) {
  const idx = new Map();
  let i = 0;
  idx.set(minDFA.start, 'M' + i++);
  for (const key of minDFA.states.keys()) {
    if (key !== minDFA.start) idx.set(key, 'M' + i++);
  }
  return idx;
}

/** Build human-readable steps log */
function buildStepsLog(groups, origIdx, dist, stateList, posOf) {
  const steps = [];

  // Merged groups (size > 1)
  for (const [root, members] of groups) {
    if (members.size > 1) {
      steps.push({
        type: 'merge',
        states: [...members].map(m => origIdx.get(m) || m),
        root:   origIdx.get(root) || root
      });
    }
  }

  // Distinguished pairs (sample, up to 20)
  const distincts = [];
  for (let i = 0; i < stateList.length && distincts.length < 20; i++) {
    for (let j = i + 1; j < stateList.length && distincts.length < 20; j++) {
      if (dist[i][j]) {
        distincts.push([
          origIdx.get(stateList[i]) || stateList[i],
          origIdx.get(stateList[j]) || stateList[j]
        ]);
      }
    }
  }
  if (distincts.length) steps.push({ type: 'distinguish', pairs: distincts });

  return steps;
}

/* ── vis.js data for min-DFA ── */
function minDFAToVisData(minDFA, minIdx) {
  const nodes = [];
  const edges = [];

  for (const [key, state] of minDFA.states) {
    const label    = minIdx.get(key) || key;
    const isStart  = key === minDFA.start;
    const isAccept = state.accept;
    const merged   = state.members && state.members.size > 1;
    nodes.push({
      id:    key,
      label: merged ? `${label}\n(${[...state.members].map(m => minDFA.original_idx ? (minDFA.original_idx.get(m) || m) : m).join('+')})`
                    : label,
      shape: 'ellipse',
      borderWidth: isAccept ? 3 : 1,
      color: {
        background: merged            ? '#2d1f5e' :
                    isStart && isAccept ? '#064e3b' :
                    isStart             ? '#1a2e1a' :
                    isAccept            ? '#1e3a5f' : '#181d2e',
        border:     merged            ? '#7c3aed' :
                    isStart && isAccept ? '#34d399' :
                    isStart             ? '#22c55e' :
                    isAccept            ? '#60a5fa' : '#2e3755',
        highlight:  { background: '#312e81', border: '#818cf8' }
      },
      font:  {
        color: merged ? '#c4b5fd' : isStart ? '#4ade80' : isAccept ? '#93c5fd' : '#94a3b8',
        size: 12, face: 'Space Mono'
      },
      title: `${isStart ? '▶ Start ' : ''}${isAccept ? '✓ Accept ' : ''}${merged ? '(merged)' : ''}\nOriginal: ${key}`,
    });
  }

  const edgeMap = new Map();
  for (const [from, row] of minDFA.transitions) {
    for (const [sym, to] of row) {
      const k = `${from}→${to}`;
      if (!edgeMap.has(k)) edgeMap.set(k, { from, to, syms: [] });
      edgeMap.get(k).syms.push(sym);
    }
  }
  let eid = 0;
  for (const { from, to, syms } of edgeMap.values()) {
    edges.push({
      id:    eid++,
      from, to,
      label: syms.join(','),
      arrows: 'to',
      color:  { color: '#5f7fff', highlight: '#818cf8' },
      font:   { color: '#a5b4fc', size: 12, face: 'Space Mono', align: 'middle' },
      smooth: { type: 'curvedCW', roundness: from === to ? 0.5 : 0.15 },
    });
  }

  nodes.push({ id: '__min_start__', label: '', shape: 'dot', size: 1, color: { background: 'transparent', border: 'transparent' } });
  edges.push({ id: eid++, from: '__min_start__', to: minDFA.start, arrows: 'to', color: { color: '#22c55e' }, label: 'start', font: { color: '#22c55e', size: 11, face: 'Space Mono' } });

  return { nodes, edges };
}

/* ── Min-DFA transition table HTML ── */
function minDFATransitionTableHTML(minDFA, minIdx) {
  const { alphabet, transitions, states, start } = minDFA;
  let html = '<table><thead><tr><th>State</th>';
  for (const s of alphabet) html += `<th>${s}</th>`;
  html += '</tr></thead><tbody>';

  const sorted = [start, ...[...states.keys()].filter(k => k !== start)];
  for (const key of sorted) {
    const st       = states.get(key);
    const label    = minIdx.get(key) || key;
    const isStart  = key === start;
    const isAccept = st.accept;
    const merged   = st.members && st.members.size > 1;
    let cls = isStart && isAccept ? 'both' : isStart ? 'start' : isAccept ? 'accept' : '';
    html += `<tr><td class="${cls}" title="merged: ${merged}">${isStart ? '▶ ' : ''}${label}${isAccept ? ' ✓' : ''}${merged ? ' *' : ''}</td>`;
    const row = transitions.get(key) || new Map();
    for (const sym of alphabet) {
      const toKey   = row.get(sym);
      const toLabel = toKey !== undefined ? (minIdx.get(toKey) || toKey) : '—';
      html += `<td>${toLabel}</td>`;
    }
    html += '</tr>';
  }
  html += '</tbody></table>';
  return html;
}

/* ── Steps log HTML ── */
function stepsLogHTML(stepsLog) {
  if (!stepsLog.length) {
    return '<div class="closure-item"><span class="rhs" style="color:var(--green)">✓ DFA is already minimal — no states were merged.</span></div>';
  }
  let html = '';
  for (const step of stepsLog) {
    if (step.type === 'merge') {
      html += `<div class="closure-item">
        <span class="lhs" style="color:var(--accent2)">Merge →</span>
        <span class="rhs">States {${step.states.join(', ')}} are equivalent → new state
          <span class="merge-group">${step.root}</span>
        </span>
      </div>`;
    } else if (step.type === 'distinguish') {
      html += `<div class="closure-item" style="flex-wrap:wrap; gap:6px;">
        <span class="lhs" style="color:var(--red)">Dist. pairs</span>
        <span class="rhs" style="flex-wrap:wrap; display:flex; gap:4px;">
          ${step.pairs.map(([a, b]) => `<span class="merge-group" style="color:var(--text3);border-color:var(--border)">(${a},${b})</span>`).join('')}
        </span>
      </div>`;
    }
  }
  return html;
}


/* ===== js/simulate.js ===== */
/**
 * simulate.js
 * ───────────
 * Simulates an input string on the minimized DFA step-by-step.
 *
 * Returns a trace array:
 *   [
 *     { stepIndex, symbol, fromState, toState, valid },
 *     ...
 *   ]
 */

'use strict';

/**
 * simulateString(minDFA, minIdx, inputStr)
 * @param {object}   minDFA   – from minimizeDFA()
 * @param {Map}      minIdx   – label map
 * @param {string}   inputStr – the string to test
 * @returns {{ trace, accepted }}
 */
function simulateString(minDFA, minIdx, inputStr) {
  const { states, start, transitions, alphabet } = minDFA;
  const alphaSet = new Set(alphabet);

  const trace   = [];
  let current   = start;

  // Initial step (before any symbol)
  trace.push({
    stepIndex: 0,
    symbol:    null,
    fromState: null,
    toState:   current,
    label:     minIdx.get(current) || current,
    valid:     true,
    note:      'Initial state'
  });

  for (let i = 0; i < inputStr.length; i++) {
    const sym = inputStr[i];

    if (!alphaSet.has(sym)) {
      trace.push({
        stepIndex: i + 1,
        symbol:    sym,
        fromState: current,
        toState:   null,
        label:     '?',
        valid:     false,
        note:      `Symbol '${sym}' not in alphabet Σ = {${alphabet.join(',')}}`
      });
      return { trace, accepted: false };
    }

    const row    = transitions.get(current) || new Map();
    const next   = row.get(sym);

    if (next === undefined || !states.has(next)) {
      trace.push({
        stepIndex: i + 1,
        symbol:    sym,
        fromState: current,
        toState:   null,
        label:     '—',
        valid:     false,
        note:      `No transition from ${minIdx.get(current)} on '${sym}' (rejected)`
      });
      return { trace, accepted: false };
    }

    trace.push({
      stepIndex: i + 1,
      symbol:    sym,
      fromState: current,
      toState:   next,
      label:     minIdx.get(next) || next,
      valid:     true,
      note:      `δ(${minIdx.get(current) || current}, ${sym}) = ${minIdx.get(next) || next}`
    });
    current = next;
  }

  const finalState = states.get(current);
  const accepted   = !!(finalState && finalState.accept);
  // Mark final step
  trace[trace.length - 1].isFinal = true;
  trace[trace.length - 1].accepted = accepted;

  return { trace, accepted };
}

/* ── Build step-log HTML ── */
function buildSimLogHTML(trace, minIdx) {
  let html = '';
  for (const step of trace) {
    if (step.stepIndex === 0) {
      html += `<div class="log-entry" data-step="0">
        <span class="state">▶ ${step.label}</span> — start
      </div>`;
    } else {
      const cls = !step.valid ? 'rejected' : (step.isFinal && step.accepted ? 'accepted' : '');
      html += `<div class="log-entry ${cls}" data-step="${step.stepIndex}">
        ${step.note}
      </div>`;
    }
  }
  return html;
}

/* ── Build tape HTML ── */
function buildTapeHTML(inputStr) {
  if (inputStr === '') {
    return '<span class="tape-label">ε (empty string)</span>';
  }
  let html = '<span class="tape-label">Input:</span>';
  for (let i = 0; i < inputStr.length; i++) {
    html += `<div class="tape-cell" id="tape-cell-${i}">${inputStr[i]}</div>`;
  }
  return html;
}

/* ── Apply step highlight ── */
function applySimStep(stepIndex, trace, network, minIdx) {
  // Update tape
  const inputLen = trace.length - 1;
  for (let i = 0; i < inputLen; i++) {
    const cell = document.getElementById(`tape-cell-${i}`);
    if (!cell) continue;
    if (i < stepIndex - 1)      cell.className = 'tape-cell passed';
    else if (i === stepIndex - 1) cell.className = 'tape-cell active';
    else                          cell.className = 'tape-cell';
  }

  // Update log highlight
  document.querySelectorAll('#sim-log .log-entry').forEach(el => {
    el.classList.remove('active');
    if (parseInt(el.dataset.step) === stepIndex) el.classList.add('active');
  });

  // Highlight current state in graph
  if (network && trace[stepIndex]) {
    const currentStateKey = trace[stepIndex].toState;
    if (currentStateKey) {
      try {
        const allNodes = network.body.data.nodes.getIds();
        const updates  = allNodes.map(id => ({
          id,
          color: id === currentStateKey ? {
            background: '#4338ca',
            border:     '#818cf8'
          } : undefined  // revert to original
        }));
        // Only update current
        network.body.data.nodes.update([{
          id:    currentStateKey,
          color: { background: '#4338ca', border: '#818cf8', highlight: { background: '#6d28d9', border: '#a78bfa' } }
        }]);
        // Revert previous
        if (stepIndex > 0 && trace[stepIndex - 1].toState) {
          const prev = trace[stepIndex - 1].toState;
          if (prev !== currentStateKey) {
            const origState = network._originalColors?.get(prev);
            if (origState) network.body.data.nodes.update([{ id: prev, color: origState }]);
          }
        }
      } catch(e) { /* vis.js might not support this */ }
    }
  }
}


/* ===== js/main.js ===== */
/**
 * main.js
 * ───────
 * Application controller — wires together all modules and manages UI state.
 */

'use strict';

/* ── Global state ── */
const APP = {
  nfa:       null,
  dfa:       null,
  dfaIdx:    null,
  minResult: null,
  alphabet:  [],
  postfix:   [],

  // vis.js networks
  nfaNet:    null,
  dfaNet:    null,
  minNet:    null,
  simNet:    null,

  // Sim state
  simTrace:  [],
  simStep:   0,
  simMode:   'run',   // 'run' | 'step'

  // Original node colors for restoration
  nfaOrigColors: new Map(),
  dfaOrigColors: new Map(),
  minOrigColors: new Map(),
  simOrigColors: new Map(),
};

/* ── vis.js options ── */
function visOptions(physics = true) {
  return {
    nodes:   { shape: 'ellipse', font: { size: 13, face: 'Space Mono' }, margin: 8 },
    edges:   { font: { size: 12, face: 'Space Mono', align: 'middle' }, arrows: { to: { scaleFactor: 0.6 } } },
    physics: physics ? {
      enabled:  true,
      solver:   'forceAtlas2Based',
      forceAtlas2Based: { gravitationalConstant: -60, springLength: 120, springConstant: 0.05 }
    } : { enabled: false },
    interaction: { hover: true, dragNodes: true, zoomView: true },
    layout: { improvedLayout: true }
  };
}

/** Create or update a vis Network */
function renderGraph(containerId, nodes, edges, storeRef, origColors, physics = true) {
  const container = document.getElementById(containerId);
  if (!container) return null;

  const nodeDs = new vis.DataSet(nodes);
  const edgeDs = new vis.DataSet(edges);

  if (storeRef.net) {
    storeRef.net.destroy();
    storeRef.net = null;
  }

  const net = new vis.Network(container, { nodes: nodeDs, edges: edgeDs }, visOptions(physics));

  // Store original node colors for highlight restoration
  origColors.clear();
  nodes.forEach(n => {
    if (n.color) origColors.set(n.id, JSON.parse(JSON.stringify(n.color)));
  });
  net._originalColors = origColors;

  storeRef.net = net;
  return net;
}

/* ── DOM helpers ── */
const $ = id => document.getElementById(id);
const show  = id => { const el=$(id); if(el) el.classList.remove('hidden'); };
const hide  = id => { const el=$(id); if(el) el.classList.add('hidden'); };
const toggle= id => { const el=$(id); if(el) el.classList.toggle('hidden'); };

/* ── Main Build Pipeline ── */
function buildPipeline() {
  const raw = $('regex-input').value.trim();
  hide('regex-error');
  hide('postfix-display');

  // ── Parse ──
  let postfixResult;
  try {
    postfixResult = regexToPostfix(raw);
  } catch (e) {
    show('regex-error');
    $('regex-error').textContent = '⚠ ' + e.message;
    return;
  }
  const { postfix, explicit } = postfixResult;
  APP.postfix  = postfix;
  APP.alphabet = getAlphabet(postfix);

  show('postfix-display');
  $('postfix-display').innerHTML =
    `<strong>Explicit:</strong> <code>${escHtml(explicit)}</code> &nbsp;·&nbsp; ` +
    `<strong>Postfix:</strong> <code>${escHtml(postfix.join(' '))}</code> &nbsp;·&nbsp; ` +
    `<strong>Σ = {${APP.alphabet.join(', ')}}</strong>`;

  // ── NFA ──
  let nfa;
  try {
    nfa = thompsonConstruction(postfix);
  } catch (e) {
    show('regex-error');
    $('regex-error').textContent = '⚠ NFA build failed: ' + e.message;
    return;
  }
  APP.nfa = nfa;

  // NFA table
  $('nfa-table').innerHTML = nfaTransitionTableHTML(nfa, APP.alphabet);

  // NFA graph
  const nfaVis = nfaToVisData(nfa);
  const nfaRef = { net: APP.nfaNet };
  APP.nfaNet = renderGraph('nfa-graph', nfaVis.nodes, nfaVis.edges, nfaRef, APP.nfaOrigColors);

  // ε-closure for NFA start
  const startClosure = epsilonClosure([nfa.start], nfa.transitions);
  $('nfa-closure-content').innerHTML = `<div class="closure-item">
    <span class="lhs">ε-closure(q${nfa.start})</span>
    <span class="rhs">= {${[...startClosure].map(s => 'q'+s).join(', ')}}</span>
  </div>`;

  show('panel-nfa');

  // ── DFA ──
  const dfa = subsetConstruction(nfa, APP.alphabet);
  APP.dfa    = dfa;
  const dfaIdx = buildDFAIndex(dfa);
  APP.dfaIdx   = dfaIdx;

  $('dfa-table').innerHTML  = dfaTransitionTableHTML(dfa, dfaIdx);
  $('dfa-closure-content').innerHTML = closureLogHTML(dfa.closureLog, dfaIdx);

  const dfaVis = dfaToVisData(dfa, dfaIdx);
  const dfaRef = { net: APP.dfaNet };
  APP.dfaNet = renderGraph('dfa-graph', dfaVis.nodes, dfaVis.edges, dfaRef, APP.dfaOrigColors);

  show('panel-dfa');

  // ── Minimized DFA ──
  const minResult = minimizeDFA(dfa, dfaIdx);
  APP.minResult   = minResult;
  const { minDFA, minIdx, stepsLog } = minResult;

  $('min-table').innerHTML = minDFATransitionTableHTML(minDFA, minIdx);
  $('min-steps-content').innerHTML = stepsLogHTML(stepsLog);

  const minVis = minDFAToVisData(minDFA, minIdx);
  const minRef = { net: APP.minNet };
  APP.minNet = renderGraph('min-graph', minVis.nodes, minVis.edges, minRef, APP.minOrigColors);

  show('panel-min');
  show('panel-sim');

  // Reset sim
  resetSim();
}

/* ── Simulation ── */
function resetSim() {
  APP.simTrace = [];
  APP.simStep  = 0;
  $('sim-tape').innerHTML  = '';
  $('sim-log').innerHTML   = '';
  hide('sim-result');
  $('btn-sim-prev').disabled = true;
  $('btn-sim-next').disabled = true;

  // Render sim graph (copy of min DFA)
  if (APP.minResult) {
    const { minDFA, minIdx } = APP.minResult;
    const minVis = minDFAToVisData(minDFA, minIdx);
    const simRef = { net: APP.simNet };
    APP.simNet = renderGraph('sim-graph', minVis.nodes, minVis.edges, simRef, APP.simOrigColors);
  }
}

function runSimulation() {
  if (!APP.minResult) return;
  const input = $('sim-input').value;   // allow empty string
  const { minDFA, minIdx } = APP.minResult;
  const { trace, accepted } = simulateString(minDFA, minIdx, input);
  APP.simTrace = trace;
  APP.simStep  = 0;

  // Tape
  $('sim-tape').innerHTML = buildTapeHTML(input);

  // Log
  $('sim-log').innerHTML = buildSimLogHTML(trace, minIdx);

  if (APP.simMode === 'run') {
    // Jump to end
    APP.simStep = trace.length - 1;
    applySimStep(APP.simStep, trace, APP.simNet, minIdx);
    showSimResult(accepted);
    $('btn-sim-prev').disabled = true;
    $('btn-sim-next').disabled = true;
  } else {
    // Step mode
    APP.simStep = 0;
    applySimStep(0, trace, APP.simNet, minIdx);
    hide('sim-result');
    $('btn-sim-prev').disabled = true;
    $('btn-sim-next').disabled = trace.length <= 1;
  }
}

function stepSim(direction) {
  if (!APP.simTrace.length) return;
  const { minIdx } = APP.minResult;
  if (direction === 'next' && APP.simStep < APP.simTrace.length - 1) APP.simStep++;
  if (direction === 'prev' && APP.simStep > 0) APP.simStep--;

  applySimStep(APP.simStep, APP.simTrace, APP.simNet, minIdx);

  $('btn-sim-prev').disabled = APP.simStep === 0;
  $('btn-sim-next').disabled = APP.simStep === APP.simTrace.length - 1;

  if (APP.simStep === APP.simTrace.length - 1) {
    const { accepted } = simulateString(APP.minResult.minDFA, APP.minResult.minIdx, $('sim-input').value);
    showSimResult(accepted);
  } else {
    hide('sim-result');
  }
}

function showSimResult(accepted) {
  const el = $('sim-result');
  el.className = 'sim-result ' + (accepted ? 'accepted' : 'rejected');
  el.textContent = accepted ? '✓  ACCEPTED' : '✗  REJECTED';
  show('sim-result');
}

/* ── Reset all ── */
function resetAll() {
  $('regex-input').value = '';
  $('sim-input').value   = '';
  hide('regex-error');
  hide('postfix-display');
  ['panel-nfa','panel-dfa','panel-min','panel-sim'].forEach(hide);
  ['nfa-table-panel','dfa-table-panel'].forEach(id => {
    const el = $(id); if (el) el.classList.remove('hidden');
  });
  [APP.nfaNet, APP.dfaNet, APP.minNet, APP.simNet].forEach(n => { try { n && n.destroy(); } catch(e){} });
  APP.nfaNet = APP.dfaNet = APP.minNet = APP.simNet = null;
  APP.nfa = APP.dfa = APP.minResult = null;
}

/* ── Export JSON ── */
function exportJSON() {
  if (!APP.minResult) { alert('Build the pipeline first.'); return; }
  const { minDFA, minIdx } = APP.minResult;

  const obj = {
    regex:    $('regex-input').value,
    alphabet: APP.alphabet,
    postfix:  APP.postfix.join(' '),
    minDFA: {
      states: [...minDFA.states.entries()].map(([k, s]) => ({
        id:     minIdx.get(k) || k,
        key:    k,
        accept: s.accept,
        start:  k === minDFA.start
      })),
      transitions: [...minDFA.transitions.entries()].map(([from, row]) => ({
        from: minIdx.get(from) || from,
        transitions: [...row.entries()].map(([sym, to]) => ({ sym, to: minIdx.get(to) || to }))
      }))
    }
  };

  const blob = new Blob([JSON.stringify(obj, null, 2)], { type: 'application/json' });
  const a    = document.createElement('a');
  a.href     = URL.createObjectURL(blob);
  a.download = 'automata.json';
  a.click();
}

/* ── Compare Regex ── */
function compareRegex() {
  const a = $('compare-a').value.trim();
  const b = $('compare-b').value.trim();
  const res = $('compare-result');
  res.classList.remove('hidden','equiv','not-equiv');

  try {
    const nfaA   = thompsonConstruction(regexToPostfix(a).postfix);
    const alphaA = getAlphabet(regexToPostfix(a).postfix);
    const nfaB   = thompsonConstruction(regexToPostfix(b).postfix);
    const alphaB = getAlphabet(regexToPostfix(b).postfix);
    const alpha  = [...new Set([...alphaA, ...alphaB])].sort();

    const dfaA   = subsetConstruction(nfaA, alpha);
    const dfaB   = subsetConstruction(nfaB, alpha);
    const mA     = minimizeDFA(dfaA, buildDFAIndex(dfaA));
    const mB     = minimizeDFA(dfaB, buildDFAIndex(dfaB));

    // Simple equivalence check: test large set of words
    const equiv  = checkEquivalence(mA.minDFA, mA.minIdx, mB.minDFA, mB.minIdx, alpha);
    res.className = 'compare-result ' + (equiv ? 'equiv' : 'not-equiv');
    res.textContent = equiv
      ? `✓  The two regex are EQUIVALENT — they accept the same language.`
      : `✗  The two regex are NOT equivalent — they differ on the tested strings.`;
  } catch (e) {
    res.className = 'compare-result not-equiv';
    res.textContent = '⚠ Error: ' + e.message;
  }
  show('compare-result');
}

/** Heuristic equivalence check via BFS over the product automaton */
function checkEquivalence(mA, idxA, mB, idxB, alphabet) {
  // BFS state = (stateA_key, stateB_key)
  const visited = new Set();
  const queue   = [[mA.start, mB.start]];
  visited.add(mA.start + '|' + mB.start);

  while (queue.length) {
    const [sa, sb] = queue.shift();
    const stA = mA.states.get(sa);
    const stB = mB.states.get(sb);
    if (!stA || !stB) return false;
    if (stA.accept !== stB.accept) return false;  // distinguishable

    for (const sym of alphabet) {
      const ta = (mA.transitions.get(sa) || new Map()).get(sym);
      const tb = (mB.transitions.get(sb) || new Map()).get(sym);
      const ka = ta || '__dead__';
      const kb = tb || '__dead__';
      const key = ka + '|' + kb;
      if (!visited.has(key)) {
        visited.add(key);
        queue.push([ka, kb]);
      }
    }
  }
  return true;
}

/* ── Utility ── */
function escHtml(s) {
  return s.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
}

/* ── Event Listeners ── */
document.addEventListener('DOMContentLoaded', () => {

  $('btn-build').addEventListener('click', buildPipeline);
  $('regex-input').addEventListener('keydown', e => { if (e.key === 'Enter') buildPipeline(); });

  $('btn-reset').addEventListener('click', resetAll);
  $('btn-export').addEventListener('click', exportJSON);

  // Example chips
  document.querySelectorAll('.chip').forEach(chip => {
    chip.addEventListener('click', () => {
      $('regex-input').value = chip.dataset.regex;
      buildPipeline();
    });
  });

  // Panel toggles
  $('nfa-toggle-table').addEventListener('click', () => toggle('nfa-table-panel'));
  $('dfa-toggle-table').addEventListener('click', () => toggle('dfa-table-panel'));
  $('dfa-show-closure').addEventListener('click', () => toggle('dfa-closure-display'));
  $('min-toggle-steps').addEventListener('click', () => toggle('min-steps-display'));

  // NFA closure toggle
  $('nfa-toggle-table').addEventListener('click', () => {});

  // Show NFA closure button (reuse table toggle label)
  // Add a second button dynamically if needed — handled via panel-tools

  // Simulation
  $('btn-sim-run').addEventListener('click', () => {
    APP.simMode = 'run';
    runSimulation();
  });
  $('btn-sim-step').addEventListener('click', () => {
    APP.simMode = 'step';
    runSimulation();
  });
  $('btn-sim-prev').addEventListener('click', () => stepSim('prev'));
  $('btn-sim-next').addEventListener('click', () => stepSim('next'));
  $('sim-input').addEventListener('keydown', e => { if (e.key === 'Enter') { APP.simMode = 'run'; runSimulation(); } });

  // Compare modal
  $('btn-compare').addEventListener('click', () => show('compare-modal'));
  $('compare-close').addEventListener('click', () => hide('compare-modal'));
  $('compare-modal').addEventListener('click', e => { if (e.target === $('compare-modal')) hide('compare-modal'); });
  $('btn-do-compare').addEventListener('click', compareRegex);

  // NFA closure display
  const nfaPanel = document.querySelector('#panel-nfa .panel-tools');
  const closureBtn = document.createElement('button');
  closureBtn.className = 'btn btn-sm';
  closureBtn.textContent = 'ε-Closure ⇅';
  closureBtn.addEventListener('click', () => toggle('nfa-closure-display'));
  nfaPanel && nfaPanel.appendChild(closureBtn);
});


