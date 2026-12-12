// Parses a typed polynomial equation into exact rational coefficients.
//
//   PolyParser.parse("2x^3 = 3/4 x - 1")  ->  { coeffs: ["2", "0", "-3/4", "1"], degree: 3, variable: "x" }
//   PolyParser.toText(["1", "0", "-5", "12"])  ->  "x^3 - 5x + 12"
//
// Accepted: + - * / ^ and parentheses, implicit multiplication (2x, 3(x+1)(x-2)),
// decimals and fractions, an optional "= right-hand side", Unicode minus and
// superscripts, and "**" for powers.  Division is allowed by constants only.
// Arithmetic is exact (BigInt fractions).  A bare list of numbers such as
// "1 0 0 0 15 12" is read as coefficients, highest degree first.
(() => {
  "use strict";

  const MAX_DEGREE = 60, WORK_DEGREE = 60, MAX_COEFF_LENGTH = 40;
  const NUMBER = /^[+-]?(\d+(\.\d*)?|\.\d+)(\/\d+)?$/;
  const SUPERSCRIPTS = { "⁰": "0", "¹": "1", "²": "2", "³": "3", "⁴": "4", "⁵": "5", "⁶": "6", "⁷": "7", "⁸": "8", "⁹": "9" };

  // ---- exact fractions
  const abs = (a) => (a < 0n ? -a : a);
  const gcd = (a, b) => { a = abs(a); b = abs(b); while (b) [a, b] = [b, a % b]; return a; };
  const frac = (n, d = 1n) => {
    if (d === 0n) throw new Error("Division by zero.");
    if (d < 0n) { n = -n; d = -d; }
    const g = gcd(n, d) || 1n;
    return { n: n / g, d: d / g };
  };
  const ZERO = frac(0n), ONE = frac(1n);
  const add = (a, b) => frac(a.n * b.d + b.n * a.d, a.d * b.d);
  const mul = (a, b) => frac(a.n * b.n, a.d * b.d);
  const neg = (a) => frac(-a.n, a.d);
  const isZero = (a) => a.n === 0n;
  const fracText = (a) => (a.d === 1n ? String(a.n) : `${a.n}/${a.d}`);

  function decimal(text) {                                   // "12.50" -> 25/2
    const [whole, part = ""] = text.split(".");
    return frac(BigInt((whole || "0") + part), 10n ** BigInt(part.length));
  }

  // ---- polynomials: arrays of fractions, index = exponent
  const trim = (p) => { while (p.length > 1 && isZero(p[p.length - 1])) p.pop(); return p; };
  const constant = (c) => [c];
  const padd = (p, q) => trim(Array.from({ length: Math.max(p.length, q.length) }, (_, i) => add(p[i] || ZERO, q[i] || ZERO)));
  const pneg = (p) => p.map(neg);
  function pmul(p, q) {
    if (p.length + q.length - 2 > WORK_DEGREE) throw new Error("That expression expands to too high a degree.");
    const out = Array.from({ length: p.length + q.length - 1 }, () => ZERO);
    p.forEach((a, i) => { if (!isZero(a)) q.forEach((b, j) => { out[i + j] = add(out[i + j], mul(a, b)); }); });
    return trim(out);
  }
  function ppow(p, k) {
    let out = [ONE];
    for (let i = 0; i < k; i++) out = pmul(out, p);
    return out;
  }

  // ---- tokens
  function tokenize(source) {
    let text = source.replace(/[−–—]/g, "-").replace(/[×·⋅∙]/g, "*").replace(/÷/g, "/").replace(/\*\*/g, "^");
    text = text.replace(/[⁰¹²³⁴⁵⁶⁷⁸⁹]+/g, (run) => "^" + [...run].map((c) => SUPERSCRIPTS[c]).join(""));
    const tokens = [];
    const pattern = /\s*(?:(\d+\.?\d*|\.\d+)|([A-Za-z])|([-+*/^()=]))/y;
    let pos = 0;
    while (pos < text.length) {
      if (/^\s*$/.test(text.slice(pos))) break;
      pattern.lastIndex = pos;
      const m = pattern.exec(text);
      if (!m) {
        const bad = text.slice(pos).trim()[0];
        throw new Error(`“${bad}” is not something a polynomial can contain.`);
      }
      if (m[1] !== undefined) tokens.push({ type: "num", value: m[1] });
      else if (m[2] !== undefined) tokens.push({ type: "var", value: m[2] });
      else tokens.push({ type: m[3] });
      pos = pattern.lastIndex;
    }
    return tokens;
  }

  function parseExpression(source) {
    const tokens = tokenize(source);
    let i = 0, variable = null;
    const peek = () => tokens[i];
    const take = (type) => (tokens[i] && tokens[i].type === type ? tokens[i++] : null);
    const startsFactor = () => { const t = peek(); return t && (t.type === "num" || t.type === "var" || t.type === "("); };

    function base() {
      const t = peek();
      if (!t) throw new Error("The expression ends too early.");
      if (take("num")) return constant(decimal(t.value));
      if (take("var")) {
        if (variable && variable !== t.value) throw new Error(`Use a single variable: found both ${variable} and ${t.value}.`);
        variable = t.value;
        return [ZERO, ONE];
      }
      if (take("(")) {
        const inner = expr();
        if (!take(")")) throw new Error("A closing parenthesis is missing.");
        return inner;
      }
      throw new Error(t.type === ")" ? "There is a closing parenthesis without an opening one." : `Unexpected “${t.type}”.`);
    }
    function factor() {
      if (take("-")) return pneg(factor());
      if (take("+")) return factor();
      let p = base();
      if (take("^")) {
        const paren = take("(");
        const e = take("num");
        if (!e || e.value.includes(".")) throw new Error("Exponents must be whole numbers, as in x^5.");
        if (paren && !take(")")) throw new Error("A closing parenthesis is missing.");
        const k = Number(e.value);
        if (k > WORK_DEGREE) throw new Error("That exponent is too large.");
        p = ppow(p, k);
      }
      return p;
    }
    function term() {
      let p = factor();
      for (;;) {
        if (take("*")) p = pmul(p, factor());
        else if (take("/")) {
          const q = factor();
          if (q.length > 1) throw new Error("Division is only possible by a number, not by an expression containing the variable.");
          if (isZero(q[0])) throw new Error("Division by zero.");
          const inv = frac(q[0].d, q[0].n);
          p = p.map((c) => mul(c, inv));
        } else if (startsFactor()) p = pmul(p, factor());      // implicit multiplication: 2x, 3(x+1)
        else return p;
      }
    }
    function expr() {
      let p = term();
      for (;;) {
        if (take("+")) p = padd(p, term());
        else if (take("-")) p = padd(p, pneg(term()));
        else return p;
      }
    }

    if (!tokens.length) throw new Error("Type a polynomial, for example x^5 - 5x + 12.");
    let p = expr();
    if (take("=")) p = padd(p, pneg(expr()));
    if (i < tokens.length) {
      const t = tokens[i];
      throw new Error(t.type === "=" ? "Use a single = sign." : t.type === ")" ? "There is a closing parenthesis without an opening one." : `Unexpected “${t.value || t.type}”.`);
    }
    return { poly: trim(p), variable: variable || "x" };
  }

  function finish(poly, variable) {
    const degree = poly.length - 1;
    if (poly.every(isZero)) throw new Error("Everything cancels: that is 0 = 0.");
    if (degree === 0) throw new Error("That is a constant: there is no variable to solve for.");
    if (degree > MAX_DEGREE) throw new Error(`That has degree ${degree}. Degrees 1 to ${MAX_DEGREE} are supported.`);
    const coeffs = poly.map(fracText).reverse();
    if (coeffs.some((c) => c.length > MAX_COEFF_LENGTH)) throw new Error("The coefficients are too large (at most 40 characters each).");
    return { coeffs, degree, variable };
  }

  function parse(source) {
    const text = String(source).trim();
    const parts = text.split(/[\s,;]+/).filter(Boolean);
    if (parts.length >= 2 && parts.every((t) => NUMBER.test(t))) {            // a list of coefficients
      const poly = parts.map((t) => {
        const [num, den] = t.split("/");
        return den ? mul(decimal(num.replace("+", "")), frac(1n, BigInt(den))) : decimal(num.replace("+", ""));
      }).reverse();
      if (isZero(poly[poly.length - 1])) throw new Error("The first coefficient in the list must not be zero.");
      return finish(poly, "x");
    }
    const { poly, variable } = parseExpression(text);
    return finish(poly, variable);
  }

  function toText(coeffs, variable = "x") {
    const n = coeffs.length - 1;
    let out = "";
    coeffs.forEach((raw, i) => {
      const text = String(raw).trim();
      if (/^[+-]?0*(\.0*)?$/.test(text) || text === "") return;
      const negative = text.startsWith("-");
      const body = text.replace(/^[+-]/, "");
      const power = n - i;
      const mono = power === 0 ? "" : power === 1 ? variable : `${variable}^${power}`;
      const coeff = body === "1" && mono ? "" : body.includes("/") && mono ? `(${body})` : body;
      out += (out ? (negative ? " - " : " + ") : negative ? "-" : "") + coeff + mono;
    });
    return out || "0";
  }

  window.PolyParser = { parse, toText, MAX_DEGREE };
})();
