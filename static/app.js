(() => {
  "use strict";

  const NUMBER = /^[+-]?(\d+(\.\d*)?|\.\d+)(\/\d+)?$/;
  const SUB = ["₀", "₁", "₂", "₃", "₄", "₅", "₆", "₇", "₈", "₉"];
  const SVG = "http://www.w3.org/2000/svg";
  const ZETA = String.raw`\zeta = e^{2\pi i/5} = \tfrac{\sqrt5-1}{4} + \tfrac{i}{4}\sqrt{10+2\sqrt5}`;
  const $ = (sel, root = document) => root.querySelector(sel);

  const DEGREE_NAME = { 1: "Linear", 2: "Quadratic", 3: "Cubic", 4: "Quartic", 5: "Quintic", 6: "Sextic", 7: "Septic", 8: "Octic", 9: "Nonic", 10: "Decic" };
  const DEGREE_BLURB = {
    1: "one rational root",
    2: "always solvable: the quadratic formula",
    3: "always solvable: Cardano's formula, with the Galois group",
    4: "always solvable: Ferrari's method, with the Galois group",
    5: "solvability test, Galois group, and radical roots when they exist",
    6: "solvability test, Galois group, and radical roots when they exist",
    7: "solvability test, Galois group, and radical roots when they exist",
    8: "solvability test, Galois group (one of 50), and radical roots when they exist",
    9: "solvability test, Galois group (one of 34), and radical roots when they exist",
    10: "solvability test, Galois group (one of 45), and radical roots when they exist",
  };
  // text is what gets typed into the box; tag is the Galois group or shape
  const EXAMPLES = {
    2: [{ text: "x^2 - x - 1", tag: "golden ratio" }, { text: "x^2 + x + 1", tag: "complex" }, { text: "2x^2 - 3x - 2", tag: "reducible" },
      { text: "x^2 = 2", tag: "C₂" }],
    3: [{ text: "x^3 - 2", tag: "S₃" }, { text: "x^3 - 3x + 1", tag: "C₃" }, { text: "x^3 + x + 1", tag: "S₃" },
      { text: "x^3 - 6x^2 + 11x - 6", tag: "reducible" }],
    4: [{ text: "x^4 - 2", tag: "D₄" }, { text: "x^4 - 10x^2 + 1", tag: "V₄" }, { text: "x^4 - 4x^2 + 2", tag: "C₄" },
      { text: "x^4 - 7x^2 - 3x + 1", tag: "A₄" }, { text: "x^4 - x - 1", tag: "S₄" }, { text: "(x^2 + 1)(x^2 - 2)", tag: "reducible" }],
    5: [{ text: "x^5 + 15x + 12", tag: "F₂₀" }, { text: "x^5 - 5x + 12", tag: "D₅" }, { text: "x^5 + x^4 - 4x^3 - 3x^2 + 3x + 1", tag: "C₅" },
      { text: "x^5 - 2", tag: "F₂₀" }, { text: "x^5 - x - 1", tag: "S₅" }, { text: "x^5 + 20x + 16", tag: "A₅" },
      { text: "x^5 - 4x + 2", tag: "S₅" }, { text: "x^5 = 1", tag: "reducible" }],
    6: [{ text: "x^6 - 2", tag: "D₆" }, { text: "x^6 - x^3 + 1", tag: "C₆" }, { text: "x^6 + x^4 - 2x^2 - 1", tag: "A₄" },
      { text: "x^6 + x^3 + 2", tag: "S₃×S₃" }, { text: "x^6 - 2x^3 + x^2 + 1", tag: "order 72" }, { text: "x^6 - x - 1", tag: "S₆" },
      { text: "x^6 + 2x^5 - x^4 + 2x^2 - 1", tag: "A₆" }, { text: "x^6 - 4x^5 - 5x^4 - 5x^2 + 4x - 1", tag: "PGL₂(5)" },
      { text: "x(x^5 - 2x^3 + x^2 + 1)", tag: "reducible" }],
    7: [{ text: "x^7 - 2", tag: "F₄₂" }, { text: "x^7 + x^6 - 12x^5 - 7x^4 + 28x^3 + 14x^2 - 9x + 1", tag: "C₇" },
      { text: "x^7 + x^6 - x^5 - x^4 - x^3 + x^2 + 2x - 1", tag: "D₇" }, { text: "x^7 - 14x^5 + 56x^3 - 56x + 22", tag: "order 21" },
      { text: "x^7 - 7x + 3", tag: "PSL₃(2)" }, { text: "x^7 + 2x^6 - 2x^4 - 2x^3 + 2x^2 + 2x - 2", tag: "A₇" },
      { text: "x^7 - x - 1", tag: "S₇" }, { text: "x^7 = 1", tag: "reducible" }],
    8: [{ text: "x^8 - 2", tag: "order 16" }, { text: "x^8 - x^4 + 1", tag: "C₂³" },
      { text: "x^8 + x^7 - 7x^6 - 6x^5 + 15x^4 + 10x^3 - 10x^2 - 4x + 1", tag: "C₈" },
      { text: "x^8 - 12x^6 + 36x^4 - 36x^2 + 9", tag: "Q₈" }, { text: "x^8 - 2x^6 + 3x^4 - x^2 + 5", tag: "C₂≀S₄" },
      { text: "(x^4 + x + 1)^2 - 2(x^2 + 1)^2", tag: "S₄≀C₂" },
      { text: "x^8 - 3x^7 + 9x^6 - 15x^5 + 23x^4 - 21x^3 + 18x^2 - 7x + 2", tag: "AGL(1,8)" },
      { text: "x^8 - 4x^7 + 7x^6 - 7x^5 + 7x^4 - 7x^3 + 7x^2 + 5x + 1", tag: "PSL₂(7)" },
      { text: "x^8 - x^7 + x^6 - 4x^4 + 4x^2 - x + 1", tag: "PGL₂(7)" }, { text: "x^8 - x^7 + x^6 - x^5 - 2x^4 + x + 2", tag: "AGL₃(2)" },
      { text: "x^8 - x^5 + x^4 + x + 2", tag: "A₈" }, { text: "x^8 - x - 1", tag: "S₈" }, { text: "x^8 = 1", tag: "reducible" }],
    9: [{ text: "x^9 - 2", tag: "order 54" }, { text: "x^9 - 9x^7 + 27x^5 - 30x^3 + 9x - 1", tag: "C₉" },
      { text: "x^9 - x^8 - 3x^6 + 3x^3 + 3x^2 + 5x + 1", tag: "D₉" }, { text: "(x^3 - 2)^3 - 2", tag: "order 162" },
      { text: "(x^3 - x)^3 - (x^3 - x) - 1", tag: "S₃≀S₃" },
      { text: "x^9 - 3x^8 + 12x^6 - 9x^5 - 27x^4 + 27x^3 + 54x^2 - 27", tag: "C₃²⋊C₄" },
      { text: "x^9 - 3x^8 + 12x^7 - 12x^6 + 12x^5 - 12x^4 + 12x^3 - 12x^2 + 9x - 3", tag: "M₉" },
      { text: "x^9 + x^8 - x^6 - x^5 - x^4 + x^3 + 2x^2 + 2x + 1", tag: "C₃²⋊D₄" },
      { text: "x^9 - 3x^8 + x^6 + 15x^5 - 13x^4 - 3x^3 + 4x - 1", tag: "ASL₂(3)" },
      { text: "x^9 - 12x^7 - 96x^6 + 30x^5 - 24x^4 + 84x^3 + 48x^2 + 105x + 72", tag: "AGL₂(3)" },
      { text: "x^9 - 3x^8 + 12x^6 - 14x^5 - 2x^4 + 12x^2 + x + 1", tag: "PSL₂(8)" },
      { text: "x^9 - 3x^8 + 3x^7 + 2x^6 - 3x^5 - 3x^4 + 8x^3 - 3x^2 + 1", tag: "PΓL₂(8)" },
      { text: "x^9 - x^8 - x^5 + x^4 + x^3 + 2x + 1", tag: "A₉" }, { text: "x^9 - x - 1", tag: "S₉" }, { text: "x^9 = 1", tag: "reducible" }],
    10: [{ text: "x^10 - 2", tag: "F₂₀×C₂" }, { text: "x^10 - x^9 + x^8 - x^7 + x^6 - x^5 + x^4 - x^3 + x^2 - x + 1", tag: "C₁₀" },
      { text: "x^10 + 6x^8 + 25x^6 + 48x^4 + 64x^2 + 47", tag: "D₅" }, { text: "x^10 - x^5 - 1", tag: "F₂₀" },
      { text: "x^10 - 2x^5 - 2", tag: "order 200" }, { text: "x^10 - 5x^6 + 5x^2 - 3", tag: "C₂≀F₂₀" },
      { text: "x^10 - 4x^8 + 12x^6 + 6x^5 - 7x^4 + 12x^2 + 4x + 1", tag: "C₅≀C₂" },
      { text: "x^10 - 2x^9 + 3x^8 + 2x^5 + 3x^4 + 5x^2 + 4", tag: "D₅≀C₂" },
      { text: "x^10 - 2x^9 + 2x^8 + 4x^7 + 14x^6 - 16x^5 - 8x^4 - 4x^3 + 16x^2 - 12x + 4", tag: "C₅²⋊C₈" },
      { text: "x^10 + 360x^6 + 4288x^5 + 169600x^2 + 1085440x + 4775936", tag: "F₂₀≀C₂" },
      { text: "x^10 - 4x^9 + 6x^8 - 2x^7 - x^6 - 22x^5 + 40x^4 - 16x^3 + 12x^2 - 24x + 8", tag: "A₅" },
      { text: "x^10 - 9x^8 + 27x^6 - 2x^5 - 27x^4 + 9x^3 - 8x + 1", tag: "S₆" },
      { text: "x^10 - 2x^9 + 3x^8 + 12x^6 - 24x^5 - 12x^4 + 36x^2 - 8x - 20", tag: "M₁₀" },
      { text: "x^10 - 4x^9 + 6x^8 - 6x^2 - 8x - 4", tag: "PΓL₂(9)" }, { text: "x^10 - x^8 + 1", tag: "C₂≀S₅" },
      { text: "x^10 - 2x^9 - x^2 + 2x - 1", tag: "A₁₀" }, { text: "x^10 - x - 1", tag: "S₁₀" }, { text: "x^10 = 1", tag: "reducible" }],
    11: [{ text: "x^11 - 2", tag: "pure" }, { text: "x^11 - x - 1", tag: "S₁₁" }, { text: "x^12 - x - 1", tag: "S₁₂" },
      { text: "x^11 + x^10 - 10x^9 - 9x^8 + 36x^7 + 28x^6 - 56x^5 - 35x^4 + 35x^3 + 15x^2 - 6x - 1", tag: "cosines" },
      { text: "x^11 - x^10 + 5x^8 + 8x^5 + 6x^4 - x^3 + x^2 + 3x + 1", tag: "D₁₁" },
      { text: "x^11 - 33x^9 + 396x^7 - 2079x^5 + 4455x^3 - 2673x - 243", tag: "De Moivre" },
      { text: "x^11 + 2x^10 - 5x^9 + 50x^8 + 70x^7 - 232x^6 + 796x^5 + 1400x^4 - 5075x^3 + 10950x^2 + 2805x - 90", tag: "M₁₁" },
      { text: "x^12 - 3x^6 + 1", tag: "reducible" }, { text: "(x^3 - 2)^4 - 3(x^3 - 2) + 1", tag: "composition" },
      { text: "(x^5 - x - 1)^3 - 2", tag: "composition" }, { text: "x^16 - 2x^8 - 1", tag: "composition" },
      { text: "x^11 - 22x^5 - 110x^4 - 154x^3 - 88x^2 - 22x - 6", tag: "undecided" },
      { text: "x^12 - 12x^9 - 6x^8 + 54x^6 - 288x^5 + 12x^4 - 108x^3 - 540x^2 - 144x + 73", tag: "undecided" },
      { text: "x^22 + x^21 + x^20 + x^19 + x^18 + x^17 + x^16 + x^15 + x^14 + x^13 + x^12 + x^11 + x^10 + x^9 + x^8 + x^7 + x^6 + x^5 + x^4 + x^3 + x^2 + x + 1", tag: "cyclotomic" },
      { text: "x^14 + 7x^12 + 21x^10 + 35x^8 - 2x^7 + 35x^6 + 21x^4 + 7x^2 + 1", tag: "reciprocal" },
      { text: "x^14 + 7x^12 + 21x^10 + 34x^8 - x^7 + 34x^6 + 21x^4 + 7x^2 + 1", tag: "reciprocal" },
      { text: "x^40 - x - 1", tag: "S₄₀" }, { text: "(x^6 - 2)(x^7 - x - 1)", tag: "reducible" }],
  };
  const FULL_DEGREE = 10;       // complete analysis up to here; general arguments above
  const FORMS_DEGREE = 20;      // exact root isolation is offered up to here
  const degreeName = (n) => DEGREE_NAME[n] ? `${DEGREE_NAME[n]} · degree ${n}` : `Degree ${n}`;
  const degreeBlurb = (n) => DEGREE_BLURB[n] || "a verdict when a general argument decides it; otherwise reported as undecided";
  const exampleKey = (n) => Math.min(n, FULL_DEGREE + 1);
  /** x₁₂: a subscript with as many digits as needed. */
  const sub = (i) => String(i).split("").map((c) => SUB[Number(c)]).join("");
  // [key, label, lowest degree it applies to]
  // [key, label, lowest degree it applies to, highest degree]
  const OPTION_LIST = [["plot", "Root plot", 1, 99], ["proof", "Proof", 1, 99], ["group", "Galois group view", 2, FULL_DEGREE],
    ["forms", "Exact forms and decimals", 1, FORMS_DEGREE], ["details", "Computation details", 1, 99]];
  const options = { plot: true, proof: true, group: true, forms: true, details: true };

  const polyInput = $("#poly"), detected = $("#detected"), optionBox = $("#options");
  let parsed = null;            // { coeffs, degree, variable } for the text in the box, or null
  let lastResult = null;        // { d, coeffs } of the analysis on screen
  let exampleDegree = 5;
  const form = $("#form"), button = $("#solve"), errorBox = $("#error");
  const result = $("#result"), tooltip = $("#tooltip");
  let requestId = 0;

  // ---------------------------------------------------------------- helpers
  function el(tag, attrs = {}, ...children) {
    const node = document.createElement(tag);
    for (const [k, v] of Object.entries(attrs)) {
      if (k === "class") node.className = v;
      else if (k === "text") node.textContent = v;
      else if (k.startsWith("on")) node.addEventListener(k.slice(2), v);
      else node.setAttribute(k, v);
    }
    for (const child of children) if (child != null) node.append(child);
    return node;
  }

  function svg(tag, attrs = {}, text) {
    const node = document.createElementNS(SVG, tag);
    for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, v);
    if (text != null) node.textContent = text;
    return node;
  }

  /** Typeset LaTeX into a new element; falls back to the source if KaTeX is unavailable. */
  function math(src, display = false) {
    const node = el(display ? "div" : "span");
    if (window.katex) {
      try {
        window.katex.render(src, node, { displayMode: display, throwOnError: false, strict: "ignore", maxExpand: 5000 });
        return node;
      } catch (_) { /* fall through */ }
    }
    node.className = "raw-tex";
    node.textContent = src;
    return node;
  }

  function mathRow(src, { hero = false, copy = src } = {}) {
    const btn = el("button", { class: "ghost", type: "button", title: "Copy LaTeX", text: "LaTeX" });
    btn.addEventListener("click", async () => {
      try {
        await navigator.clipboard.writeText(copy);
        btn.textContent = "Copied";
      } catch (_) {
        btn.textContent = "Copy failed";
      }
      setTimeout(() => (btn.textContent = "LaTeX"), 1400);
    });
    return el("div", { class: "math-row" + (hero ? " hero" : "") }, el("div", { class: "math", tabindex: "0" }, math(src, true)), btn);
  }

  /** Prose with $inline$ and $$display$$ LaTeX, as produced by the proof generator. */
  function rich(text, tag = "p") {
    const node = el(tag);
    text.split("$$").forEach((block, i) => {
      if (i % 2) {
        node.append(el("span", { class: "math-block" }, math(block, true)));
      } else {
        block.split("$").forEach((piece, j) => node.append(j % 2 ? math(piece) : piece));
      }
    });
    return node;
  }

  function coefficientTex(text) {
    const t = text.replace(/^\+/, "");
    const neg = t.startsWith("-");
    const body = neg ? t.slice(1) : t;
    const [num, den] = body.split("/");
    return { neg, zero: /^[0.]*$/.test(num), one: den === undefined && /^1(\.0*)?$/.test(num), tex: den ? `\\frac{${num}}{${den}}` : num };
  }

  function previewTex(values) {
    let out = "";
    values.forEach((raw, i) => {
      const text = raw.trim().replace("−", "-") || "0";
      if (!NUMBER.test(text)) return;
      const c = coefficientTex(text);
      if (c.zero) return;
      const power = values.length - 1 - i;
      const mono = power === 0 ? "" : power === 1 ? "x" : `x^{${power}}`;
      const coeff = c.one && mono ? "" : c.tex;
      out += (out ? (c.neg ? " - " : " + ") : c.neg ? "-" : "") + coeff + mono;
    });
    return (out || "0") + " = 0";
  }

  function showError(message) {
    errorBox.textContent = message;
    errorBox.hidden = !message;
  }

  /** Parse the box, show what was understood, and offer the options for that degree. */
  function readPolynomial() {
    let problem = null;
    try {
      parsed = window.PolyParser.parse(polyInput.value);
    } catch (e) {
      parsed = null;
      problem = e.message;
    }
    polyInput.classList.remove("invalid");
    if (!parsed) {
      detected.replaceChildren(el("span", { class: "hint", text: polyInput.value.trim() ? problem : "Type a polynomial to begin." }));
      optionBox.replaceChildren();
      return problem;
    }
    const n = parsed.degree;
    detected.replaceChildren(
      el("span", { class: "degree-badge", text: degreeName(n) }),
      el("span", { class: "understood" }, math(previewTex(parsed.coeffs))),
      el("span", { class: "hint", text: degreeBlurb(n) }));
    optionBox.replaceChildren(el("span", { class: "options-title", text: "Show" }));
    for (const [key, label, from, to] of OPTION_LIST) {
      if (n < from || n > to) continue;
      const box = el("input", { type: "checkbox" });
      box.checked = options[key];
      box.addEventListener("change", () => {
        options[key] = box.checked;
        if (lastResult) render(lastResult.d, lastResult.coeffs);
      });
      optionBox.append(el("label", { class: "option" }, box, label));
    }
    if (exampleKey(n) !== exampleDegree) showExamples(exampleKey(n));
    return null;
  }

  function showExamples(n) {
    exampleDegree = n;
    for (const b of document.querySelectorAll("#example-degrees .seg")) b.setAttribute("aria-pressed", String(Number(b.dataset.degree) === n));
    const chips = $("#examples");
    chips.replaceChildren();
    for (const ex of EXAMPLES[n] || []) {
      const chip = el("button", { class: "chip", type: "button" }, el("span", { class: "chip-text", text: ex.text }), el("span", { class: "tag", text: ex.tag }));
      chip.addEventListener("click", () => { polyInput.value = ex.text; readPolynomial(); solve(); });
      chips.append(chip);
    }
  }

  // ---------------------------------------------------------------- plot
  function niceStep(raw) {
    const p = Math.pow(10, Math.floor(Math.log10(raw)));
    const f = raw / p;
    return (f < 1.5 ? 1 : f < 3.5 ? 2 : f < 7.5 ? 5 : 10) * p;
  }

  function fmtTick(v, step) {
    const digits = Math.max(0, -Math.floor(Math.log10(step) + 1e-9));
    return v.toFixed(Math.min(digits, 6)).replace("-", "−");
  }

  function shortValue(p) {
    const f = (v) => Math.abs(v).toPrecision(5);
    if (p.im === 0) return (p.re < 0 ? "−" : "") + f(p.re);
    return `${p.re < 0 ? "−" : ""}${f(p.re)} ${p.im < 0 ? "−" : "+"} ${f(p.im)} i`;
  }

  function setActive(indices, on) {
    for (const i of indices) {
      result.querySelectorAll(`[data-root~="${i}"]`).forEach((n) => n.classList.toggle("active", on));
    }
  }

  function showTip(target, text) {
    const box = target.getBoundingClientRect();
    tooltip.textContent = text;
    tooltip.style.left = `${box.left + box.width / 2}px`;
    tooltip.style.top = `${box.top}px`;
    tooltip.hidden = false;
  }

  function plot(points) {
    const W = 372, H = 336, left = 52, right = 14, top = 14, bottom = 26;
    const side = Math.min(W - left - right, H - top - bottom);
    const cx0 = left + side / 2, cy0 = top + side / 2;
    const extent = Math.max(1e-9, ...points.map((p) => Math.max(Math.abs(p.re), Math.abs(p.im))));
    const step = niceStep(extent / 2.2);
    const R = Math.max(step, Math.ceil((extent * 1.18) / step) * step);
    const X = (v) => cx0 + (v / R) * (side / 2);
    const Y = (v) => cy0 - (v / R) * (side / 2);

    const root = svg("svg", { class: "plot", viewBox: `0 0 ${W} ${H}`, role: "img",
      "aria-label": "The roots plotted in the complex plane; the table below lists the same values." });
    const count = Math.round(R / step);
    for (let k = -count; k <= count; k++) {
      const t = k * step;
      if (k !== 0) {
        root.append(svg("line", { class: "grid", x1: X(t), x2: X(t), y1: Y(-R), y2: Y(R) }));
        root.append(svg("line", { class: "grid", x1: X(-R), x2: X(R), y1: Y(t), y2: Y(t) }));
      }
      // tick labels sit on the outer edges so they never collide with a root near an axis
      root.append(svg("text", { class: "tick", x: X(t), y: Y(-R) + 16, "text-anchor": "middle" }, fmtTick(t, step)));
      root.append(svg("text", { class: "tick", x: X(-R) - 7, y: Y(t) + 3.5, "text-anchor": "end" },
        k === 0 ? "0" : fmtTick(t, step) + "i"));
    }
    root.append(svg("line", { class: "axis", x1: X(-R), x2: X(R), y1: Y(0), y2: Y(0) }));
    root.append(svg("line", { class: "axis", x1: X(0), x2: X(0), y1: Y(-R), y2: Y(R) }));
    root.append(svg("text", { class: "axis-name", x: X(R) - 4, y: Y(0) - 6, "text-anchor": "end" }, "Re"));
    root.append(svg("text", { class: "axis-name", x: X(0) + 6, y: Y(R) + 11 }, "Im"));

    // coincident (repeated) roots share one mark
    const groups = [];
    points.forEach((p, i) => {
      const g = groups.find((q) => Math.hypot(q.re - p.re, q.im - p.im) < R * 1e-6);
      if (g) g.ids.push(i); else groups.push({ re: p.re, im: p.im, ids: [i] });
    });
    for (const g of groups) {
      const cx = X(g.re), cy = Y(g.im);
      const label = g.ids.map((i) => "x" + sub(i)).join(", ");
      const crowded = points.length > 12;                    // too many roots to name each one on the plot
      const node = svg("g", { class: "pt", "data-root": g.ids.join(" "), tabindex: "0" });
      node.append(svg("circle", { class: "dot", cx, cy, r: crowded ? 3.5 : 5 }));
      // name label pushed outward from the origin, away from the axes and the other roots
      const far = Math.hypot(g.re, g.im) > R * 1e-6;
      const ux = far ? g.re / Math.hypot(g.re, g.im) : Math.SQRT1_2;
      const uy = far ? g.im / Math.hypot(g.re, g.im) : Math.SQRT1_2;
      const onAxis = Math.abs(uy) < 0.2;
      if (!crowded) node.append(svg("text", { class: "name",
        x: cx + (onAxis ? 0 : 13 * ux), y: cy - (onAxis ? 12 : 13 * uy) + (onAxis ? 0 : 4.5),
        "text-anchor": onAxis ? "middle" : ux > 0.3 ? "start" : ux < -0.3 ? "end" : "middle" }, label));
      node.append(svg("circle", { class: "hit", cx, cy, r: 14 }));
      const tip = `${label} ≈ ${shortValue(points[g.ids[0]])}`;
      const on = () => { setActive(g.ids, true); showTip(node.querySelector(".dot"), tip); };
      const off = () => { setActive(g.ids, false); tooltip.hidden = true; };
      node.addEventListener("mouseenter", on);
      node.addEventListener("mouseleave", off);
      node.addEventListener("focus", on);
      node.addEventListener("blur", off);
      root.append(node);
    }
    return root;
  }

  function valuesTable(points) {
    const table = el("table", { class: "values" });
    const body = el("tbody");
    points.forEach((p, i) => {
      const row = el("tr", { "data-root": String(i) },
        el("td", { text: "x" + sub(i) }),
        el("td", { text: p.text.replace(/-/g, "−") }));
      row.addEventListener("mouseenter", () => setActive([i], true));
      row.addEventListener("mouseleave", () => setActive([i], false));
      body.append(row);
    });
    table.append(body);
    return points.length > 12 ? el("div", { class: "values-scroll", tabindex: "0" }, table) : table;
  }

  // ---------------------------------------------------------------- result cards
  const ICON_YES = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M5 12.5l4.5 4.5L19 7.5"/></svg>';
  const ICON_NO = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" aria-hidden="true"><path d="M6.5 6.5l11 11M17.5 6.5l-11 11"/></svg>';

  const ICON_MAYBE = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M8.5 9a3.5 3.5 0 1 1 5.2 3c-1 .6-1.7 1.3-1.7 2.6"/><path d="M12 18.4v.1"/></svg>';

  function verdictCard(d) {
    const open = d.solvable === null;                       // degrees above ten can end without a verdict
    const card = el("section", { class: "card verdict " + (open ? "maybe" : d.solvable ? "yes" : "no") });
    const icon = el("div", { class: "icon" });
    icon.innerHTML = open ? ICON_MAYBE : d.solvable ? ICON_YES : ICON_NO;       // static markup defined above
    const head = el("div", {},
      el("h2", { text: open ? "Not decided" : d.solvable ? "Solvable by radicals" : "Not solvable by radicals" }),
      el("div", { class: "poly" }, math(`f(x) = ${d.polynomial}`)));
    const tile = (k, v) => el("div", { class: "tile" }, el("span", { class: "k", text: k }), el("span", { class: "v" }, v));
    const facts = d.proof.facts;
    const tiles = el("div", { class: "tiles" });
    if (d.group) {
      tiles.append(tile("Galois group", math(d.group.latex)));
      if (d.group.order !== null) tiles.append(tile("Group order", String(d.group.order)));
    } else if (d.irreducible) {
      tiles.append(tile("Degree", String(d.degree)));
    } else {
      tiles.append(tile("Over the rationals", "reducible"));
    }
    tiles.append(tile("Real roots", String(facts.real)), tile("Non-real roots", String(facts.nonreal)));
    card.append(icon, head, tiles);

    if (d.kind === "general") {
      const text = rich(d.summary);
      text.className = "why";
      card.append(text);
      return card;
    }
    const why = el("p", { class: "why" });
    if (d.kind === "reducible" && d.unsolved) {
      why.append("The polynomial factors as ", math(d.factorisation), ", but the factor ", math(d.unsolved.factor),
        " has Galois group ", math(d.unsolved.group), ", which is not solvable. Its roots have no expression in radicals.");
    } else if (d.kind === "reducible") {
      why.append("The polynomial factors as ", math(d.factorisation), d.degree >= 6
        ? ". Every factor is solvable by radicals, so all the roots can be written out."
        : ". Every factor has degree at most four, so the quadratic, cubic and quartic formulas give all the roots.");
    } else if (d.kind === "low") {
      why.append(d.degree === 1 ? "A linear equation has one rational root."
        : `Every ${d.family} equation is solvable by radicals: ${d.method} gives the roots.`);
    } else if (d.kind === "decic") {
      why.append("Its Galois group ", math(d.group.latex), d.structure === "pairs"
        ? " preserves a partition of the ten roots into five blocks of two, and permutes those five blocks through a solvable group. So the equation reduces to a solvable quintic followed by quadratic equations."
        : " preserves a partition of the ten roots into two blocks of five, and acts on each block through a solvable group. So the equation reduces to two quintics over a quadratic field, each solvable with fifth roots.");
    } else if (d.kind === "nonic") {
      why.append("Its Galois group ", math(d.group.latex), d.structure === "affine"
        ? " is one of the seven primitive groups of degree 9 that are solvable: it is built from the nine translations of a plane over the field with three elements and a group of linear maps of that plane. The roots are sums of cube roots."
        : " preserves a partition of the nine roots into three blocks of three, so the equation reduces to cubic equations over a cubic field, which Cardano's formula solves.");
    } else if (d.kind === "octic") {
      why.append("Its Galois group ", math(d.group.latex), d.structure === "affine"
        ? " is one of the two primitive groups of degree 8 that are solvable: it is built from the translations of a three-dimensional space over the field with two elements and a group of order 7 or 21. The roots are sums of square roots of numbers that need seventh roots."
        : " preserves a partition of the eight roots into " + (d.structure === "pairs" ? "four blocks of two" : "two blocks of four")
          + ", so the equation reduces to quartic and quadratic equations, which are solved by radicals.");
    } else if (d.kind === "septic") {
      why.append("Its Galois group ", math(d.group.latex), " lies in the affine group ", math("\\mathrm{AGL}(1,7)"),
        ", which is solvable, so the roots can be written with square roots, cube roots and seventh roots.");
    } else if (d.kind === "sextic") {
      why.append("Its Galois group ", d.group ? math(d.group.latex) : "", " preserves a partition of the six roots into ",
        d.structure === "triples" ? "two blocks of three" : "three blocks of two",
        ", so the equation reduces to cubic and quadratic equations, which are solved by radicals.");
    } else if (d.kind === "radical") {
      if (d.group.name === "F20") why.append("Its Galois group is the Frobenius group ", math("F_{20}"));
      else why.append("Its Galois group ", math(d.group.latex), " is contained in the Frobenius group ", math("F_{20}"));
      why.append(", which is solvable, so the roots can be written with square roots and fifth roots.");
    } else {
      why.append("Its Galois group ", math(d.group.latex),
        " is not a solvable group. No expression built from the coefficients with arithmetic and roots of any degree equals a root of this polynomial.");
    }
    card.append(why);
    if (d.kind === "low") for (const note of d.notes) card.append(el("p", { class: "why", text: note }));
    if (d.kind === "radical") {
      card.append(el("p", { class: "why", text: d.real_root_count === 5
        ? "All five roots are real (the casus irreducibilis), so any radical formula has to pass through complex numbers."
        : "There is exactly one real root, and it is written below with real radicals only." }));
    }
    return card;
  }

  const VERDICT_BADGE = { solvable: ["yes", "solvable"], unsolvable: ["no", "not solvable"], undecided: ["maybe", "not decided"] };

  /** Buttons that load a related polynomial (a factor, or the outer polynomial of a composition). */
  function openButton(coeffs, label) {
    return el("button", { class: "ghost", type: "button", text: label, onclick: () => analyse(coeffs) });
  }

  function generalCard(d) {
    const card = el("section", { class: "card" });
    if (d.parts) {
      card.append(el("h3", { text: "Factor by factor" }),
        el("p", { class: "prose", text: "A polynomial is solvable by radicals exactly when each of its irreducible factors is." }));
      const table = el("table", { class: "data" },
        el("thead", {}, el("tr", {}, el("th", { text: "Factor" }), el("th", { text: "Degree" }), el("th", { text: "Verdict" }),
          el("th", { text: "Galois group" }), el("th", { text: "" }))));
      const tb = el("tbody");
      for (const part of d.parts) {
        const [cls, word] = VERDICT_BADGE[part.verdict];
        tb.append(el("tr", {},
          el("td", { class: "factor-cell" }, math(part.factor + (part.multiplicity > 1 ? `\\ \\text{(${part.multiplicity} times)}` : ""))),
          el("td", { text: String(part.degree) }),
          el("td", {}, el("span", { class: "badge " + cls, text: word })),
          el("td", {}, part.group ? math(part.group) : el("span", { class: "hint", text: part.degree === 1 ? "trivial" : "not identified" })),
          el("td", {}, part.degree > 1 ? openButton(part.coeffs, "Open") : null)));
      }
      table.append(tb);
      card.append(el("div", { class: "table-scroll" }, table));
      return card;
    }
    if (d.verdict === "solvable") {
      card.append(el("h3", { text: "How the roots are written" }));
      for (const item of d.recipe) card.append(item.tex ? mathRow(item.tex) : rich(item.text));
    } else if (d.verdict === "unsolvable") {
      card.append(el("h3", { text: "Why there is no formula" }));
      card.append(el("p", { class: "prose", text:
        "Above degree ten this tool has no table of groups to work through. Instead it uses arguments that apply in "
        + "every degree: the way the polynomial factors modulo prime numbers shows which permutations of the roots "
        + "are symmetries, and classical theorems of Galois, Jordan and Burnside say what a solvable group can and "
        + "cannot contain. For this polynomial those arguments are conclusive. The proof below gives each step." }));
    } else {
      card.append(el("h3", { text: "What is known" }));
      card.append(el("p", { class: "prose", text:
        "Above degree ten this tool gives a verdict only when a general argument proves it: a shape that is solvable "
        + "by construction, or elements of the Galois group that no solvable group could contain. Neither was found "
        + "here, so the question is left open rather than guessed." }));
    }
    if (d.evidence && d.verdict === "undecided") {
      const ev = d.evidence;
      card.append(el("p", { class: "prose", text:
        `Factor degrees of the polynomial modulo ${ev.primes} primes (up to ${ev.largest_prime}). Each pattern is the `
        + "cycle structure of a symmetry of the roots; the most frequent are listed." }));
      const table = el("table", { class: "data" },
        el("thead", {}, el("tr", {}, el("th", { text: "Factor degrees" }), el("th", { text: "Primes" }))));
      const tb = el("tbody");
      for (const row of ev.types) tb.append(el("tr", {}, el("td", {}, math(row.degrees)), el("td", { text: String(row.count) })));
      table.append(tb);
      card.append(el("div", { class: "table-scroll" }, table));
      card.append(el("p", { class: "prose", text:
        `${ev.distinct} different patterns were seen; the largest order of a symmetry found is ${ev.max_order}.` }));
    }
    if (d.links.length) {
      const row = el("div", { class: "open-links" });
      for (const link of d.links) {
        const item = el("div", { class: "open-link" }, el("span", { class: "hint", text: link.note + ":" }), math(link.label + " = 0"),
          openButton(link.coeffs, "Solve it"));
        row.append(item);
      }
      card.append(row);
    }
    return card;
  }

  function rootsCard(d) {
    if (d.kind === "general") return generalCard(d);
    const card = el("section", { class: "card" });
    if (d.kind === "radical") {
      if (d.closed_form) {
        card.append(el("h3", { text: "The real root" }), mathRow(`x_0 = ${d.closed_form}`, { hero: true }));
      }
      card.append(el("h3", { text: "All five roots" }));
      const lines = d.formula.map((f) => `${f.lhs} &= ${f.rhs}`).join(" \\\\ ");
      card.append(mathRow(`\\begin{aligned} ${lines} \\end{aligned}`));
      const where = el("p", { class: "prose" });
      where.append("where ", math(ZETA), " and");
      card.append(where);
      for (const t of d.terms) card.append(mathRow(`${t.name} = ${t.latex}`));

      const full = el("div", { hidden: "" });
      d.roots_full.forEach((r, i) => full.append(mathRow(`x_{${i}} = ${r}`)));
      const toggle = el("button", { class: "ghost wide", type: "button", text: "Write every root out in full" });
      toggle.addEventListener("click", () => {
        full.hidden = !full.hidden;
        toggle.textContent = full.hidden ? "Write every root out in full" : "Hide the full expressions";
      });
      card.append(toggle, full);
    } else if (d.kind === "sextic") {
      card.append(el("h3", { text: "All six roots" }), rich(d.summary));
      const lines = d.lines.map((f) => `${f.lhs} &= ${f.rhs}`).join(" \\\\ ");
      card.append(mathRow(`\\begin{aligned} ${lines} \\end{aligned}`));
      card.append(el("p", { class: "prose", text: "where" }));
      for (const t of d.where) card.append(mathRow(`${t.name} = ${t.latex}`));
      const full = el("div", { hidden: "" });
      d.roots_full.forEach((r, i) => full.append(mathRow(`x_{${i}} = ${r}`)));
      const toggle = el("button", { class: "ghost wide", type: "button", text: "Write every root out in full" });
      toggle.addEventListener("click", () => {
        full.hidden = !full.hidden;
        toggle.textContent = full.hidden ? "Write every root out in full" : "Hide the full expressions";
      });
      card.append(toggle, full);
    } else if (d.kind === "nonic" || d.kind === "decic") {
      card.append(el("h3", { text: d.kind === "decic" ? "All ten roots" : "All nine roots" }), rich(d.summary));
      const lines = d.lines.map((f) => `${f.lhs} &= ${f.rhs}`).join(" \\\\ ");
      card.append(mathRow(`\\begin{aligned} ${lines} \\end{aligned}`));
      card.append(el("p", { class: "prose", text: d.structure === "affine" ? "where the square roots and cube roots are principal values and"
        : d.kind === "decic" ? "where the square roots and fifth roots are principal values and" : "where" }));
      for (const t of d.where) card.append(mathRow(`${t.name} = ${t.latex}`));
      if (d.roots_full) {
        const full = el("div", { hidden: "" });
        let built = false;
        const label = "Write every root out in full";
        const toggle = el("button", { class: "ghost wide", type: "button", text: label });
        toggle.addEventListener("click", () => {
          if (!built) {                                       // these are long: typeset them only on request
            built = true;
            d.roots_full.forEach((r, i) => full.append(mathRow(`x_{${i}} = ${r}`)));
          }
          full.hidden = !full.hidden;
          toggle.textContent = full.hidden ? label : "Hide the full expressions";
        });
        card.append(toggle, full);
      }
    } else if (d.kind === "octic") {
      card.append(el("h3", { text: "All eight roots" }), rich(d.summary));
      const lines = d.lines.map((f) => `${f.lhs} &= ${f.rhs}`).join(" \\\\ ");
      card.append(mathRow(`\\begin{aligned} ${lines} \\end{aligned}`));
      card.append(el("p", { class: "prose", text: "where" }));
      if (d.inner) {
        const b = d.inner;
        card.append(mathRow(`s_k = \\sqrt{b_k}\\qquad (k = 0, \\dots, 6)`));
        const intro = el("p", { class: "prose" });
        intro.append("and ", math("b_0, \\dots, b_6"), " are the seven roots of ", math(`${b.polynomial} = 0`),
          ", a septic with Galois group ", math(b.group), ". They are real",
          b.negative ? `, and ${b.negative === 7 ? "all" : b.negative} of them ${b.negative === 1 ? "is" : "are"} negative, so ${b.negative === 1 ? "that square root is" : "those square roots are"} imaginary` : "",
          ". In radicals, with ", math("\\zeta = e^{2\\pi i/7}"), ":");
        card.append(intro);
        const inner = b.formula.map((f) => `${f.lhs} &= ${f.rhs}`).join(" \\\\ ");
        card.append(mathRow(`\\begin{aligned} ${inner} \\end{aligned}`));
        for (const t of b.terms) card.append(mathRow(`${t.name} = ${t.latex}`));
        if (b.where.length) {
          const note = el("p", { class: "prose" });
          note.append("Here ", math("w_0, w_1, w_2"), " are the three roots of ", math(`${b.cubic} = 0`), ", given by Cardano's formula:");
          card.append(note);
          for (const t of b.where) card.append(mathRow(`${t.name} = ${t.latex}`));
        }
      } else {
        for (const t of d.where) card.append(mathRow(`${t.name} = ${t.latex}`));
      }
      const full = el("div", { hidden: "" });
      let built = false;
      const label = d.inner ? "Write ζ and every b out in full" : "Write every root out in full";
      const toggle = el("button", { class: "ghost wide", type: "button", text: label });
      toggle.addEventListener("click", () => {
        if (!built) {                                         // these are long: typeset them only on request
          built = true;
          if (d.inner) {
            full.append(el("p", { class: "prose", text: "The seventh root of unity in radicals:" }), mathRow(`\\zeta = ${d.inner.zeta}`));
            d.inner.roots_full.forEach((r, i) => full.append(mathRow(`b_{${i}} = ${r}`)));
          } else {
            d.roots_full.forEach((r, i) => full.append(mathRow(`x_{${i}} = ${r}`)));
          }
        }
        full.hidden = !full.hidden;
        toggle.textContent = full.hidden ? label : "Hide the full expressions";
      });
      card.append(toggle, full);
    } else if (d.kind === "septic") {
      if (d.closed_form) {
        card.append(el("h3", { text: "The real root" }), mathRow(`x_0 = ${d.closed_form}`, { hero: true }));
      }
      card.append(el("h3", { text: "All seven roots" }));
      const lines = d.formula.map((f) => `${f.lhs} &= ${f.rhs}`).join(" \\\\ ");
      card.append(mathRow(`\\begin{aligned} ${lines} \\end{aligned}`));
      const where = el("p", { class: "prose" });
      where.append("where ", math("\\zeta = e^{2\\pi i/7}"), " and");
      card.append(where);
      for (const t of d.terms) card.append(mathRow(`${t.name} = ${t.latex}`));
      if (d.where.length) {
        const note = el("p", { class: "prose" });
        note.append("Here ", math("w_0, w_1, w_2"), " are the three roots of ", math(`${d.cubic} = 0`),
          ", given by Cardano's formula, and each product ", math("\\rho_j\\,\\rho_{7-j}"), " is one of them:");
        card.append(note);
        for (const t of d.where) card.append(mathRow(`${t.name} = ${t.latex}`));
      }
      const extra = el("div", { hidden: "" });
      let built = false;
      const toggle = el("button", { class: "ghost wide", type: "button", text: "Write ζ and every root out in full" });
      toggle.addEventListener("click", () => {
        if (!built) {                                         // these are long: typeset them only on request
          built = true;
          extra.append(el("p", { class: "prose", text: "The seventh root of unity in radicals:" }), mathRow(`\\zeta = ${d.zeta}`));
          d.roots_full.forEach((r, i) => extra.append(mathRow(`x_{${i}} = ${r}`)));
        }
        extra.hidden = !extra.hidden;
        toggle.textContent = extra.hidden ? "Write ζ and every root out in full" : "Hide the full expressions";
      });
      card.append(toggle, extra);
    } else if (d.kind === "low") {
      card.append(el("h3", { text: d.degree === 1 ? "The root" : `Exact roots, by ${d.method}` }));
      d.roots.forEach((r, i) => card.append(mathRow(`x_{${i}} = ${r}`)));
      if (d.definitions.length) {
        card.append(el("p", { class: "prose", text: "where the shared sub-expressions are" }));
        for (const t of d.definitions) card.append(mathRow(`${t.name} = ${t.latex}`));
      }
    } else if (d.kind === "reducible") {
      card.append(el("h3", { text: d.unsolved ? "The roots that have a radical form" : "Exact roots" }));
      d.roots.forEach((r, i) => card.append(mathRow(`x_{${i}} = ${r}`)));
      if (d.unsolved) {
        const note = el("p", { class: "prose" });
        note.append("The others are the roots of ", math(d.unsolved.factor),
          ". They are listed numerically alongside and in other exact forms further down.");
        card.append(note);
      }
      if (d.definitions.length) {
        card.append(el("p", { class: "prose", text: "where the shared sub-expressions are" }));
        for (const t of d.definitions) card.append(mathRow(`${t.name} = ${t.latex}`));
      }
    } else if (d.degree === 10) {
      card.append(el("h3", { text: "Why there is no formula" }));
      card.append(el("p", { class: "prose", text:
        "A decic is solvable by radicals in two situations. Its symmetries must respect a division of the roots into "
        + "five pairs or into two sets of five, and in addition the quintic that this division leads to must itself "
        + "be solvable. Twenty-four of the forty-five possible groups are of these kinds. This equation has one of "
        + "the other twenty-one: its group contains a non-abelian simple group, which no tower of radicals can "
        + "produce. The proof below pins the group down, and the roots themselves appear in other exact forms "
        + "further down." }));
    } else if (d.degree === 9) {
      card.append(el("h3", { text: "Why there is no formula" }));
      card.append(el("p", { class: "prose", text:
        "A nonic is solvable by radicals in two situations. Either its symmetries respect a division of the roots "
        + "into three sets of three, so that the equation comes apart into cubics; or its Galois group is one of seven "
        + "groups of motions of a plane with nine points. Thirty of the thirty-four possible groups are of these "
        + "kinds. This equation has one of the other four: its group contains a non-abelian simple group, which no "
        + "tower of radicals can produce. The proof below pins the group down, and the roots themselves appear in "
        + "other exact forms further down." }));
    } else if (d.degree === 8) {
      card.append(el("h3", { text: "Why there is no formula" }));
      card.append(el("p", { class: "prose", text:
        "An octic is solvable by radicals in two situations. Either its symmetries respect a division of the roots "
        + "into four pairs or into two sets of four, so that the equation comes apart into quartics and quadratics; or "
        + "its Galois group is one of two special groups of order 56 and 168. Forty-five of the fifty possible groups "
        + "are of these kinds. This equation has one of the other five: its group contains a non-abelian simple group, "
        + "which no tower of radicals can produce. The proof below pins the group down, and the roots themselves "
        + "appear in other exact forms further down." }));
    } else if (d.degree === 7) {
      card.append(el("h3", { text: "Why there is no formula" }));
      card.append(el("p", { class: "prose", text:
        "Seven is prime, and for an irreducible equation of prime degree Galois gave a simple test: it is solvable by "
        + "radicals only if no symmetry of the roots, other than the identity, fixes two of them. This equation has a "
        + "symmetry that breaks that rule. The proof below exhibits it, and the roots themselves appear in other exact "
        + "forms further down." }));
    } else if (d.degree === 6) {
      card.append(el("h3", { text: "Why there is no formula" }));
      card.append(el("p", { class: "prose", text:
        "A sextic is solvable by radicals only if it splits into two cubics over a quadratic field, or into three "
        + "quadratics over a cubic field. This one does neither: its Galois group contains a 5-cycle, which no "
        + "solvable group of degree 6 does. The proof below gives the details, and the roots themselves appear in "
        + "other exact forms further down." }));
    } else {
      card.append(el("h3", { text: "Why there is no formula" }));
      const p1 = el("p", { class: "prose" });
      p1.append("A quintic is solvable by radicals only if a certain degree-six polynomial built from its roots, the ",
        el("strong", { text: "sextic resolvent" }), ", has a rational root. For this quintic the resolvent is");
      card.append(p1, mathRow(d.details.resolvent));
      card.append(el("p", { class: "prose",
        text: "and it has none. The complete argument is in the proof below, and the roots themselves are given in other exact forms further down." }));
    }
    return card;
  }

  function plotCard(d) {
    return el("section", { class: "card" },
      el("h3", { text: "Roots in the complex plane" }), plot(d.numeric),
      valuesTable(d.numeric));
  }

  function proofCard(d) {
    const list = el("ol", { class: "proof" });
    for (const step of d.proof.steps) {
      list.append(el("li", {}, el("h4", { text: step.title }), rich(step.body)));
    }
    return el("section", { class: "card" }, el("h3", { text: d.proof.heading }), list);
  }

  // ---- exact formats (lazy: fetched after the main result is on screen)
  function formatsCard(d, coeffs) {
    const body = el("div", {}, el("p", { class: "prose", text: "Isolating the roots exactly…" }));
    const card = el("section", { class: "card" }, el("h3", { text: "Exact forms of the roots" }), body);
    const mine = requestId;

    async function load(digits) {
      let f;
      try {
        const r = await fetch("/api/formats", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ coeffs, digits }) });
        f = await r.json();
      } catch (_) {
        f = { ok: false, error: "Could not reach the server." };
      }
      if (mine !== requestId) return;
      if (!f.ok) {
        body.replaceChildren(el("p", { class: "error", text: f.error || "Root isolation failed." }));
        return;
      }
      const sp = f.special;
      const rows = [
        ["Nested radicals", !!d.solvable, d.solvable ? (d.kind === "general" ? "they exist: see above" : "shown above")
          : d.solvable === null ? "not decided" : "impossible: the Galois group is not solvable"],
        ["Bring radical", !!sp.bring, sp.bring ? "one real root, below" : sp.reason || sp.bring_reason || "not available here"],
        ["Hypergeometric function", !!sp.hypergeometric, sp.hypergeometric ? "one root, below" : sp.reason || "not available here"],
        ["RootOf with certified isolation", true, "every root, below"],
        ["Decimals to any precision", true, "every root, below"],
      ];
      const table = el("table", { class: "data formats" },
        el("thead", {}, el("tr", {}, el("th", { text: "Solution format" }), el("th", { text: "Applies" }), el("th", { text: "For this polynomial" }))));
      const tb = el("tbody");
      for (const [name, ok, note] of rows) {
        tb.append(el("tr", {}, el("td", { text: name }),
          el("td", {}, el("span", { class: "flag " + (ok ? "yes" : "no"), text: ok ? "✓ yes" : "– no" })), el("td", { text: note })));
      }
      table.append(tb);
      const out = [el("div", { class: "table-scroll" }, table)];

      if (sp.hypergeometric || sp.bring) {
        out.push(el("h3", { text: "Special functions" }));
        const intro = el("p", { class: "prose" });
        intro.append("Dividing by the leading coefficient puts this quintic in Bring–Jerrard form ",
          math("x^5 + px + q"), " with ", math(`p = ${sp.p}`), " and ", math(`q = ${sp.q}`), ".");
        out.push(intro);
        if (sp.bring) {
          out.push(mathRow(sp.bring.latex));
          const note = el("p", { class: "prose" });
          note.append("Here ", math("\\operatorname{BR}(a)"), " is the Bring radical, the unique real root of ",
            math("t^5 + t + a"), `. Value: ${sp.bring.value.replace(/-/g, "−")}`);
          out.push(note);
        }
        if (sp.hypergeometric) {
          out.push(mathRow(sp.hypergeometric.latex));
          out.push(el("p", { class: "prose", text:
            (sp.hypergeometric.inside_disc ? "The series converges at this argument. " : "The argument lies outside the unit disc, so the function is taken by analytic continuation. ")
            + `Checked against the polynomial; value: ${sp.hypergeometric.value.replace(/-/g, "−")}` }));
        }
      }

      out.push(el("h3", { text: "RootOf and isolating boxes" }));
      const intro = el("p", { class: "prose" });
      intro.append("Each root is named ", math("\\operatorname{RootOf}(f, k)"),
        ": real roots in increasing order, then the non-real ones. The boxes have rational corners, were computed in exact arithmetic, and each contains exactly one root.");
      out.push(intro);
      const digitsPick = el("select", { "aria-label": "Digits" });
      for (const n of [30, 50, 100, 500, 1000, 2000]) digitsPick.append(el("option", Object.assign({ value: n, text: `${n} digits` }, n === f.digits ? { selected: "" } : {})));
      digitsPick.addEventListener("change", () => { digitsPick.disabled = true; load(Number(digitsPick.value)); });
      for (const r of f.roots) {
        const name = `\\operatorname{RootOf}(f, ${r.index})` + (r.multiplicity > 1 ? `\\ \\text{(multiplicity ${r.multiplicity})}` : "");
        out.push(el("div", { class: "rootof" }, el("div", { class: "rootof-head" }, math(`${name}:\\quad ${r.interval}`)),
          el("div", { class: "digits", tabindex: "0", text: r.decimal.replace(/-/g, "−") })));
      }
      out.push(el("div", { class: "digits-pick" }, el("span", { class: "hint", text: "Precision of the decimals" }), digitsPick));
      body.replaceChildren(...out);
    }
    load(50);
    return card;
  }

  function detailsCard(d, coeffs) {
    const facts = el("dl", { class: "facts" });
    const add = (k, v) => facts.append(el("dt", { text: k }), el("dd", {}, v));
    if (d.details) {
      if (d.details.discriminant) add("Discriminant", math(d.details.discriminant));
      if (d.details.resolvent_cubic) add("Resolvent cubic", math(d.details.resolvent_cubic));
      if (d.details.scale && d.details.scale !== 1) add("Integer model", math(`h(y),\\quad y = ${d.details.scale}\\,x`));
      if (d.details.resolvent) {
        add("Sextic resolvent", math(d.details.resolvent));
        add("Rational root of the resolvent", d.details.resolvent_root === null ? "none" : math(String(d.details.resolvent_root)));
        if (d.details.transform !== "y") add("Tschirnhaus transformation", d.details.transform);
      }
      for (const row of d.details.rows || []) add(row.label, row.tex ? math(row.tex) : row.text);
      if (d.details.structures) {
        const names = { triples: "two blocks of three (quadratic subfield)", pairs: "three blocks of two (cubic subfield)" };
        add("Block systems found", d.details.structures.length ? d.details.structures.map((k) => names[k]).join("; ") : "none: the group is primitive");
      }
      if (d.details.precision) add("Working precision", `${d.details.precision} digits`);
    }
    if (d.check_places !== null) add("Numerical check", `radical expressions match the roots to ${d.check_places} decimal places`);
    add("Computed in", `${d.elapsed_ms} ms`);
    const body = el("div", { class: "details-body" }, facts);

    if (d.kind === "radical") {
      const status = el("span", { class: "status",
        text: "Optional: confirm the formula symbolically by computing the minimal polynomial of x₀." });
      const btn = el("button", { class: "ghost wide", type: "button", text: "Prove exactly" });
      btn.addEventListener("click", async () => {
        btn.disabled = true;
        status.className = "status";
        status.textContent = "Working symbolically. This can take a minute or more…";
        try {
          const r = await fetch("/api/prove", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ coeffs }) });
          const p = await r.json();
          if (p.status === "verified") {
            status.className = "status ok";
            status.textContent = `Verified: the minimal polynomial of x₀ is exactly f (${(p.elapsed_ms / 1000).toFixed(1)} s).`;
          } else if (p.status === "timeout") {
            status.textContent = `Not finished within ${p.limit} s. The numerical check above still holds.`;
          } else {
            status.className = "status fail";
            status.textContent = p.error || "The symbolic check did not confirm the formula.";
          }
        } catch (_) {
          status.className = "status fail";
          status.textContent = "Could not reach the server.";
        }
        btn.disabled = false;
      });
      body.append(el("div", { class: "prove" }, btn, status));
    }
    return el("details", { class: "card" }, el("summary", { text: "Details of the computation" }), body);
  }

  function render(d, coeffs) {
    lastResult = { d, coeffs };
    const cards = [verdictCard(d)];
    cards.push(options.plot ? el("div", { class: "columns" }, rootsCard(d), plotCard(d)) : rootsCard(d));
    if (options.proof) cards.push(proofCard(d));
    const group = options.group && d.group && window.QS.symmetryCard ? window.QS.symmetryCard(d) : null;
    if (group) cards.push(group);
    if (options.forms && d.degree <= FORMS_DEGREE) cards.push(formatsCard(d, coeffs));
    if (options.details) cards.push(detailsCard(d, coeffs));
    result.replaceChildren(...cards);
    result.hidden = false;
  }

  // ---------------------------------------------------------------- actions
  async function solve({ scroll = true } = {}) {
    const problem = readPolynomial();
    if (!parsed) {
      polyInput.classList.add("invalid");
      showError(problem);
      return;
    }
    const values = parsed.coeffs;
    showError("");
    const mine = ++requestId;
    button.disabled = true;
    button.classList.add("busy");
    try {
      const r = await fetch("/api/solve", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ coeffs: values }) });
      const d = await r.json();
      if (mine !== requestId) return;
      if (!d.ok) {
        showError(d.error || "Something went wrong.");
        return;
      }
      render(d, values);
      history.replaceState(null, "", "?c=" + values.map(encodeURIComponent).join(","));
      if (scroll) result.scrollIntoView({ behavior: "smooth", block: "start" });
    } catch (_) {
      if (mine === requestId) showError("Could not reach the server. Is it still running?");
    } finally {
      if (mine === requestId) {
        button.disabled = false;
        button.classList.remove("busy");
      }
    }
  }

  /** Put a polynomial given by its coefficients (highest degree first) into the box. */
  function setCoefficients(values) {
    polyInput.value = window.PolyParser.toText(values.map(String));
    readPolynomial();
  }

  function showView(name, push = true) {
    for (const view of document.querySelectorAll(".view")) view.hidden = view.id !== "view-" + name;
    for (const tab of document.querySelectorAll(".tab")) tab.setAttribute("aria-selected", String(tab.dataset.view === name));
    if (push) history.replaceState(null, "", location.pathname + (name === "solve" ? location.search : "#" + name));
    document.dispatchEvent(new CustomEvent("qs:view", { detail: name }));
  }

  /** Load coefficients (a5..a0) into the solver view and run it. */
  function analyse(values) {
    showView("solve", false);
    setCoefficients(values);
    solve();
  }

  window.QS = { el, svg, math, mathRow, rich, previewTex, analyse, showView, SUB };

  function init() {
    for (const tab of document.querySelectorAll(".tab")) tab.addEventListener("click", () => showView(tab.dataset.view));
    const fromHash = () => {
      const name = location.hash.slice(1);
      if (name === "generate" || name === "search") showView(name, false);
      else if (!name) showView("solve", false);
    };
    window.addEventListener("hashchange", fromHash);
    fromHash();
    const degrees = $("#example-degrees");
    for (const n of [2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) {
      degrees.append(el("button", { class: "seg", type: "button", "data-degree": n, "aria-pressed": "false",
        text: DEGREE_NAME[n] || "Higher", onclick: () => showExamples(n) }));
    }
    showExamples(5);
    polyInput.addEventListener("input", () => { showError(""); readPolynomial(); });
    form.addEventListener("submit", (e) => { e.preventDefault(); solve(); });

    const fromUrl = new URLSearchParams(location.search).get("c");
    if (fromUrl) {
      const parts = fromUrl.split(",").map((s) => s.trim());
      if (parts.length >= 2 && parts.length <= window.PolyParser.MAX_DEGREE + 1 && parts.every((s) => NUMBER.test(s))) {
        setCoefficients(parts);
        solve({ scroll: false });
        return;
      }
    }
    readPolynomial();
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init);
  else init();
})();
