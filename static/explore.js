// Generator of solvable quintics to decics, database search and statistics.
(() => {
  "use strict";
  const { el, math, mathRow, rich, previewTex, analyse } = window.QS;
  const $ = (sel, root = document) => root.querySelector(sel);
  const polyTex = (coeffs) => previewTex(coeffs.map(String)).replace(/ = 0$/, "");
  const fmt = (n) => n.toLocaleString("en-US");

  const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a || 1; };
  const frac = (n, d) => { const g = gcd(n, d) * (d < 0 ? -1 : 1); n /= g; d /= g; return d === 1 ? String(n) : `${n}/${d}`; };

  const KIND = { 5: ["quintic", "Quintics"], 6: ["sextic", "Sextics"], 7: ["septic", "Septics"], 8: ["octic", "Octics"], 9: ["nonic", "Nonics"], 10: ["decic", "Decics"] };

  function degreeSwitch(host, onChange) {
    for (const n of [5, 6, 7, 8, 9, 10]) {
      host.append(el("button", { class: "seg", type: "button", "data-degree": n, "aria-pressed": String(n === 5),
        text: KIND[n][1], onclick: () => {
          for (const b of host.children) b.setAttribute("aria-pressed", String(Number(b.dataset.degree) === n));
          onChange(n);
        } }));
    }
  }

  // ------------------------------------------------------------ families
  const QUINTIC_FAMILIES = [
    { id: "demoivre", name: "De Moivre", tex: "x^5 - 5a\\,x^3 + 5a^2x - b",
      params: [{ k: "a", min: -6, max: 6, v: 1 }, { k: "b", min: -40, max: 40, v: 3 }],
      coeffs: ({ a, b }) => [1, 0, -5 * a, 0, 5 * a * a, -b],
      why: "Solvable for every a and b: x = u + v, where u⁵ and v⁵ are the two roots of t² − bt + a⁵ and uv = a.",
      formula: ({ a, b }) => {
        const disc = b * b - 4 * a ** 5;
        const half = (sign) => `\\sqrt[5]{\\frac{${b} ${sign} \\sqrt{${disc}}}{2}}`;
        return `x = ${half("+")} + ${half("-")}`;
      },
      // numerical sanity check of the closed form before it is displayed
      check: ({ a, b }) => {
        const disc = b * b - 4 * a ** 5;
        if (disc < 0) return false;
        const r5 = (z) => Math.sign(z) * Math.pow(Math.abs(z), 0.2);
        const v = r5((b + Math.sqrt(disc)) / 2) + r5((b - Math.sqrt(disc)) / 2);
        return Math.abs(v ** 5 - 5 * a * v ** 3 + 5 * a * a * v - b) < 1e-6 * (1 + Math.abs(v) ** 5);
      },
      caveat: "The two fifth roots must be chosen so that their product is a. The family does not guarantee irreducibility." },
    { id: "pure", name: "Pure", tex: "x^5 - a",
      params: [{ k: "a", min: -60, max: 60, v: 2 }],
      coeffs: ({ a }) => [1, 0, 0, 0, 0, -a],
      why: "The roots are the five fifth roots of a. The group is F₂₀ unless a is a perfect fifth power." },
    { id: "trinomial", name: "Trinomial", tex: "x^5 + \\frac{5\\mu^4(4\\nu+3)}{\\nu^2+1}\\,x + \\frac{4\\mu^5(2\\nu+1)(4\\nu+3)}{\\nu^2+1}",
      params: [{ k: "μ", min: -4, max: 4, v: 1, skip: [0] }, { k: "ν", min: -9, max: 9, v: 0 }],
      coeffs: ({ μ, ν }) => {
        const den = ν * ν + 1;
        return [1, 0, 0, 0, frac(5 * μ ** 4 * (4 * ν + 3), den), frac(4 * μ ** 5 * (2 * ν + 1) * (4 * ν + 3), den)];
      },
      why: "Spearman and Williams: these are the solvable quintics of the form x⁵ + ax + b. μ = 1, ν = 0 gives x⁵ + 15x + 12 and ν = −2 gives x⁵ − 5x + 12." },
    { id: "lehmer", name: "Lehmer (C₅)", tex: "x^5 + n^2x^4 - (2n^3+6n^2+10n+10)x^3 + (n^4+5n^3+11n^2+15n+5)x^2 + (n^3+4n^2+10n+10)x + 1",
      params: [{ k: "n", min: -8, max: 8, v: 0 }],
      coeffs: ({ n }) => [1, n * n, -(2 * n ** 3 + 6 * n * n + 10 * n + 10), n ** 4 + 5 * n ** 3 + 11 * n * n + 15 * n + 5, n ** 3 + 4 * n * n + 10 * n + 10, 1],
      why: "Emma Lehmer's quintics: the Galois group is cyclic of order 5 and all five roots are real, so the radical form passes through complex numbers." },
    { id: "brumer", name: "Brumer (D₅)", tex: "x^5 + (t-3)x^4 + (s-t+3)x^3 + (t^2-t-2s-1)x^2 + s\\,x + t",
      params: [{ k: "s", min: -9, max: 9, v: 1 }, { k: "t", min: -9, max: 9, v: 2 }],
      coeffs: ({ s, t }) => [1, t - 3, s - t + 3, t * t - t - 2 * s - 1, s, t],
      why: "Brumer's family: the group is dihedral of order 10 for generic s and t. Special values can drop to C₅ or make the polynomial reducible; the check below says which." },
  ];

  const SEXTIC_FAMILIES = [
    { id: "cubic-x2", name: "Cubic in x²", tex: "x^6 + a\\,x^4 + b\\,x^2 + c",
      params: [{ k: "a", min: -6, max: 6, v: 1 }, { k: "b", min: -6, max: 6, v: -2 }, { k: "c", min: -6, max: 6, v: -1 }],
      coeffs: ({ a, b, c }) => [1, 0, a, 0, b, 0, c],
      why: "Put w = x²: that is a cubic in w, solved by Cardano's formula, and then x = ±√w. The roots come in pairs ±x, so the group preserves three blocks of two." },
    { id: "quad-x3", name: "Quadratic in x³", tex: "x^6 + a\\,x^3 + b",
      params: [{ k: "a", min: -9, max: 9, v: 1 }, { k: "b", min: -9, max: 9, v: 2 }],
      coeffs: ({ a, b }) => [1, 0, 0, a, 0, 0, b],
      why: "Put u = x³: a quadratic in u, and each of its two roots has three cube roots. The group preserves two blocks of three." },
    { id: "pure6", name: "Pure", tex: "x^6 - a",
      params: [{ k: "a", min: -60, max: 60, v: 2 }],
      coeffs: ({ a }) => [1, 0, 0, 0, 0, 0, -a],
      why: "The roots are the six sixth roots of a. For most a the group is dihedral of order 12." },
    { id: "conjugate", name: "Two conjugate cubics", tex: "(x^3 + a\\,x + b)^2 - d\\,(c\\,x + e)^2",
      params: [{ k: "a", min: -3, max: 3, v: 0 }, { k: "b", min: -3, max: 3, v: 1 }, { k: "c", min: -3, max: 3, v: 1 },
        { k: "e", min: -3, max: 3, v: 0 }, { k: "d", values: [-7, -3, -2, -1, 2, 3, 5, 6, 7], v: 2 }],
      coeffs: ({ a, b, c, e, d }) => [1, 0, 2 * a, 2 * b, a * a - d * c * c, 2 * a * b - 2 * d * c * e, b * b - d * e * e],
      why: "A difference of squares over ℚ(√d): it factors as (x³ + ax + b + √d(cx + e))·(x³ + ax + b − √d(cx + e)), two conjugate cubics, each solved by Cardano's formula. The group is generically S₃ ≀ S₂ of order 72." },
    { id: "palindromic", name: "Palindromic type", tex: "(x^2 + r)^3 + p\\,x^2(x^2 + r) + q\\,x^3",
      params: [{ k: "p", min: -6, max: 6, v: 1 }, { k: "q", min: -6, max: 6, v: 1 }, { k: "r", min: -3, max: 3, v: 1, skip: [0] }],
      coeffs: ({ p, q, r }) => [1, 0, 3 * r + p, q, 3 * r * r + p * r, 0, r ** 3],
      why: "Dividing by x³ gives the cubic w³ + pw + q in w = x + r/x, and then x² − wx + r = 0. With r = 1 these are palindromic sextics." },
    { id: "gras", name: "Gras (C₆)", tex: "x^6 - 2t\\,x^5 - (5t+15)x^4 - 20x^3 + 5t\\,x^2 + (2t+6)x + 1",
      params: [{ k: "t", min: -12, max: 12, v: 1 }],
      coeffs: ({ t }) => [1, -2 * t, -(5 * t + 15), -20, 5 * t, 2 * t + 6, 1],
      why: "Gras's simplest sextic fields: the Galois group is cyclic of order 6 whenever the polynomial is irreducible, which the check below confirms for each t." },
  ];

  // Gaussian periods of conductor n (a prime = 1 mod m, or 49 for m = 7): the m sums of zeta_n^k over
  // the cosets of the subgroup of m-th powers.  Their polynomial has integer coefficients, recovered
  // here by rounding (the solver re-checks the result).  The periods may be non-real, so the
  // arithmetic is complex: numbers are [re, im].
  function periodPolynomial(n, m = 7) {
    const units = [];
    for (let k = 1; k < n; k++) if (gcd(k, n) === 1) units.push(k);
    const order = (g) => { let k = 1, v = g % n; while (v !== 1) { v = (v * g) % n; k++; } return k; };
    const g = units.find((u) => u > 1 && order(u) === units.length);
    const powers = [1];
    for (let i = 1; i < units.length; i++) powers.push((powers[i - 1] * g) % n);
    let poly = [[1, 0]];
    for (let i = 0; i < m; i++) {
      let re = 0, im = 0;
      for (let j = i; j < powers.length; j += m) {
        re += Math.cos((2 * Math.PI * powers[j]) / n);
        im += Math.sin((2 * Math.PI * powers[j]) / n);
      }
      poly = [...poly, [0, 0]].map((c, k) => {
        const p = k ? poly[k - 1] : [0, 0];
        return [c[0] - (re * p[0] - im * p[1]), c[1] - (re * p[1] + im * p[0])];
      });
    }
    return poly.map((c) => Math.round(c[0]) + 0);
  }

  // D7 has no family as simple as the others.  These are the D7 septics with the smallest
  // coefficients in the database, one for each quadratic field Q(sqrt(d)) inside the splitting field.
  const DIHEDRAL = { "-71": [1, 2, -1, -1, 1, -1, -1, 1], "-151": [1, 3, -1, 3, 0, 1, -1, 1], "-223": [1, 1, 4, 0, 1, -2, 1, 3], "-251": [1, 0, 4, 2, 2, 0, -3, -2] };

  const SEPTIC_FAMILIES = [
    { id: "demoivre7", name: "De Moivre", tex: "x^7 - 7a\\,x^5 + 14a^2x^3 - 7a^3x - b",
      params: [{ k: "a", min: -4, max: 4, v: 1 }, { k: "b", min: -40, max: 40, v: 3 }],
      coeffs: ({ a, b }) => [1, 0, -7 * a, 0, 14 * a * a, 0, -7 * a ** 3, -b],
      why: "Solvable for every a and b: x = u + v, where u⁷ and v⁷ are the two roots of t² − bt + a⁷ and uv = a. The group is F₄₂ of order 42 in general.",
      formula: ({ a, b }) => {
        const disc = b * b - 4 * a ** 7;
        const half = (sign) => `\\sqrt[7]{\\frac{${b} ${sign} \\sqrt{${disc}}}{2}}`;
        return `x = ${half("+")} + ${half("-")}`;
      },
      check: ({ a, b }) => {
        const disc = b * b - 4 * a ** 7;
        if (disc < 0) return false;
        const r7 = (z) => Math.sign(z) * Math.pow(Math.abs(z), 1 / 7);
        const v = r7((b + Math.sqrt(disc)) / 2) + r7((b - Math.sqrt(disc)) / 2);
        return Math.abs(v ** 7 - 7 * a * v ** 5 + 14 * a * a * v ** 3 - 7 * a ** 3 * v - b) < 1e-6 * (1 + Math.abs(v) ** 7);
      },
      caveat: "The two seventh roots must be chosen so that their product is a. The family does not guarantee irreducibility." },
    { id: "pure7", name: "Pure", tex: "x^7 - a",
      params: [{ k: "a", min: -60, max: 60, v: 2 }],
      coeffs: ({ a }) => [1, 0, 0, 0, 0, 0, 0, -a],
      why: "The roots are the seven seventh roots of a. The group is F₄₂ unless a is a perfect seventh power." },
    { id: "order21", name: "Order 21", plain: true, tex: "x^7 - 7a\\,x^5 + 14a^2x^3 - 7a^3x - a^3(2s+n) = 0, \\qquad a = s^2 + sn + 2n^2",
      params: [{ k: "s", min: -3, max: 3, v: 0 }, { k: "n", min: -3, max: 3, v: 1, skip: [0] }],
      coeffs: ({ s, n }) => {
        const a = s * s + s * n + 2 * n * n;
        return [1, 0, -7 * a, 0, 14 * a * a, 0, -7 * a ** 3, -(a ** 3) * (2 * s + n)];
      },
      why: "A De Moivre septic with b = a³(2s + n). Its quadratic t² − bt + a⁷ has discriminant −7(a³n)², so the only square root needed is √−7, which the seventh roots of unity already provide (√−7 = ζ + ζ² + ζ⁴ − ζ³ − ζ⁵ − ζ⁶). That halves the group from F₄₂ to C₇⋊C₃ of order 21, and all seven roots are real.",
      caveat: "When 2s + n = 0 the constant term vanishes and the polynomial is reducible." },
    { id: "periods", name: "Cyclic (C₇)", plain: true, tex: "\\prod_{i=0}^{6}\\bigl(x - \\eta_i\\bigr) = 0, \\qquad \\eta_i = \\sum_{h \\in H} \\zeta_n^{\\,g^i h}",
      params: [{ k: "n", values: [29, 43, 49, 71, 113, 127, 197, 211, 239, 281, 337, 379, 421, 449, 463, 491], v: 29 }],
      coeffs: ({ n }) => periodPolynomial(n),
      why: "Gaussian periods: ζₙ is a primitive n-th root of unity, g generates the units modulo n and H is the subgroup of seventh powers. The seven periods are permuted in a cycle, so the Galois group is C₇ and all roots are real. The conductors offered are 49 and primes n ≡ 1 (mod 7)." },
    { id: "dihedral7", name: "Dihedral (D₇)", plain: true, tex: "\\text{the smallest } D_7 \\text{ septic whose splitting field contains } \\mathbb{Q}(\\sqrt{d})",
      params: [{ k: "d", values: Object.keys(DIHEDRAL).map(Number).sort((x, y) => Math.abs(x) - Math.abs(y) || x - y), v: -71 }],
      coeffs: ({ d }) => DIHEDRAL[d],
      why: "D₇ has no family as simple as the others, so this one is a table. Among all septics with coefficients up to ±5, the dihedral ones belong to just four quadratic fields ℚ(√d): d = −71, −151, −223 and −251, the first four imaginary quadratic fields with class number 7. For each d this is the D₇ septic with the smallest coefficients; over ℚ(√d) its group shrinks to the seven rotations." },
  ];

  // Octics with a primitive solvable group, from a septic field with roots r_0..r_6 on which the group
  // acts by i -> ai + b: with g_i = t - r_i, the roots are the eight sums of square roots
  // s_i = sqrt(g_i g_{i+1} g_{i+2} g_{i+4}) whose signs satisfy s_i s_{i+1} s_{i+3} = N / g_{i+6}.
  // The coefficients outgrow double precision, so they are tabulated (build_database.affine_table).
  const AFFINE = {
    "periods:29:-4": [1,0,-4604,-162928,-269666,76894112,1494070260,10980553552,27854852073], "periods:29:-3": [1,0,-992,-3264,548544,10829952,84993280,301343360,444465344],
    "periods:29:-2": [1,0,20,3344,47486,312864,1222852,4298448,11599081], "periods:29:-1": [1,0,4,-32,91,-140,378,-1135,1311],
    "periods:29:0": [1,0,-92,144,3102,-7008,-37484,63056,257321], "periods:29:1": [1,0,-64,-448,-3616,16512,359680,1206912,1259968],
    "periods:29:2": [1,0,-332,2576,87934,49952,-3834780,12072400,165259689], "periods:29:3": [1,0,-500,-3552,41301,468372,716818,-2905079,-607189],
    "periods:29:4": [1,0,-6844,-305776,-2652514,81947040,1623241012,6265719120,-9853424279], "periods:43:-4": [1,0,-3940,-151152,-2077890,-6122848,107365996,946206736,2106475785],
    "periods:43:-3": [1,0,-700,-8704,18046,938048,6460660,17801024,16758729], "periods:43:-2": [1,0,36,272,1422,5984,23156,52240,46809],
    "periods:43:-1": [1,0,-148,576,2094,-10816,-3236,47872,-30567], "periods:43:0": [1,0,-340,-112,22798,66080,-201380,-828016,-532167],
    "periods:43:1": [1,0,-300,-1792,12750,322112,4883876,36963136,99076665], "periods:43:2": [1,0,-460,16656,429246,-1460512,-47107100,419077264,5557193769],
    "periods:43:3": [1,0,-1924,45632,4311262,56199104,-296663924,-3920366080,44322185769], "periods:43:4": [1,0,-6468,-87664,15421854,594168224,5575070924,-14289663728,36798844713],
    "periods:71:-4": [1,0,-4684,43600,9947246,-92375200,-9577808444,87579851600,4560738865881], "periods:71:-3": [1,0,-1668,11840,2574,-62234560,400153388,64417202560,757675557081],
    "periods:71:-2": [1,0,-964,-24752,-443986,8878624,632478636,10127410000,51750941625], "periods:71:-1": [1,0,-988,-13568,195854,6740672,69688564,320224448,553997721],
    "periods:71:0": [1,0,-828,3920,131358,-772384,1180340,7888,-638679], "periods:71:1": [1,0,-244,1600,80126,-1611200,14464476,-61270400,97945641],
    "periods:71:2": [1,0,332,-2480,62654,-515680,4755868,-23567920,61605801], "periods:71:3": [1,0,-204,2048,128094,2005184,17022116,84518080,213177225],
    "periods:71:4": [1,0,-3628,-114608,-431986,27352672,406096164,1838624848,2156584761], "demoivre:8:-4": [1,0,-1316,-26768,-141946,628768,6636700,2055664,-53875199],
    "demoivre:8:-3": [1,0,-1148,-14224,148302,3008992,6535508,-80876752,-314211751], "demoivre:8:-2": [1,0,28,112,-42,-3808,5180,72304,203665],
    "demoivre:8:-1": [1,0,196,-784,16142,-85792,731668,-2379856,4907161], "demoivre:8:0": [1,0,28,112,294,1568,4508,6640,8225],
    "demoivre:8:1": [1,0,196,-784,17934,-114464,706580,-1722448,3912601], "demoivre:8:2": [1,0,28,112,182,-224,4732,25456,33649],
    "demoivre:8:3": [1,0,-1148,-14224,153678,3611104,20738900,36356912,-140455], "demoivre:8:4": [1,0,-1316,-26768,-141498,678944,7969052,17229808,5415361],
    "demoivre:22:-4": [1,0,-1316,-26768,-143318,584864,6115732,-758532,-61393269], "demoivre:22:-3": [1,0,-1148,-14224,131838,2482144,857780,-108322128,-371993335],
    "demoivre:22:-2": [1,0,28,112,-728,-6944,-1288,74796,198814], "demoivre:22:-1": [1,0,196,-784,10654,-60704,369460,-1015248,6839721],
    "demoivre:22:0": [1,0,28,112,294,1568,4508,3420,30275], "demoivre:22:1": [1,0,196,-784,23422,-139552,1068788,-3911376,10415881],
    "demoivre:22:2": [1,0,28,112,868,2912,11200,16524,38010], "demoivre:22:3": [1,0,-1148,-14224,170142,4137952,26416628,62977968,43246889],
    "demoivre:22:4": [1,0,-1316,-26768,-140126,722848,8490020,20037564,12799171],
  };

  const OCTIC_FAMILIES = [
    { id: "quartic-x2", name: "Quartic in x²", tex: "x^8 + a\\,x^6 + b\\,x^4 + c\\,x^2 + d",
      params: [{ k: "a", min: -6, max: 6, v: -2 }, { k: "b", min: -6, max: 6, v: 3 }, { k: "c", min: -6, max: 6, v: -1 }, { k: "d", min: -6, max: 6, v: 5 }],
      coeffs: ({ a, b, c, d }) => [1, 0, a, 0, b, 0, c, 0, d],
      why: "Put w = x²: that is a quartic in w, solved by Ferrari's method, and then x = ±√w. The roots come in pairs ±x, so the group preserves four blocks of two; in general it is C₂≀S₄ of order 384." },
    { id: "quad-x4", name: "Quadratic in x⁴", tex: "x^8 + a\\,x^4 + b",
      params: [{ k: "a", min: -9, max: 9, v: 1 }, { k: "b", min: -9, max: 9, v: 2 }],
      coeffs: ({ a, b }) => [1, 0, 0, 0, a, 0, 0, 0, b],
      why: "Put u = x⁴: a quadratic in u, and each of its two roots has four fourth roots. The group is a 2-group of order at most 64, so only square roots are needed." },
    { id: "pure8", name: "Pure", tex: "x^8 - a",
      params: [{ k: "a", min: -60, max: 60, v: 2 }],
      coeffs: ({ a }) => [1, 0, 0, 0, 0, 0, 0, 0, -a],
      why: "The roots are the eight eighth roots of a. For most a the group has order 32; for a = 2 it is the semidihedral group of order 16, because √2 is already a combination of eighth roots of unity." },
    { id: "conjugate8", name: "Two conjugate quartics", tex: "(x^4 + a\\,x + b)^2 - d\\,(x^2 + c\\,x + e)^2",
      params: [{ k: "a", min: -3, max: 3, v: 1 }, { k: "b", min: -3, max: 3, v: 1 }, { k: "c", min: -3, max: 3, v: 0 },
        { k: "e", min: -3, max: 3, v: 1 }, { k: "d", values: [-7, -3, -2, -1, 2, 3, 5, 6, 7], v: 2 }],
      coeffs: ({ a, b, c, e, d }) => [1, 0, 0, 2 * a, 2 * b - d, -2 * d * c, a * a - d * (c * c + 2 * e), 2 * a * b - 2 * d * c * e, b * b - d * e * e],
      why: "A difference of squares over ℚ(√d): it factors as (x⁴ + ax + b + √d(x² + cx + e))·(x⁴ + ax + b − √d(x² + cx + e)), two conjugate quartics, each solved by Ferrari's method. The group is generically S₄≀C₂ of order 1152, the largest solvable group of degree 8." },
    { id: "palindromic8", name: "Palindromic type", tex: "(x^2 + 1)^4 + p\\,x^2(x^2 + 1)^2 + q\\,x^3(x^2 + 1) + r\\,x^4",
      params: [{ k: "p", min: -6, max: 6, v: 1 }, { k: "q", min: -6, max: 6, v: 1 }, { k: "r", min: -6, max: 6, v: 1 }],
      coeffs: ({ p, q, r }) => [1, 0, 4 + p, q, 6 + 2 * p + r, q, 4 + p, 0, 1],
      why: "Dividing by x⁴ gives the quartic w⁴ + pw² + qw + r in w = x + 1/x, and then x² − wx + 1 = 0. The coefficients read the same forwards and backwards, and the roots pair up as x and 1/x." },
    { id: "periods8", name: "Cyclic (C₈)", plain: true, tex: "\\prod_{i=0}^{7}\\bigl(x - \\eta_i\\bigr) = 0, \\qquad \\eta_i = \\sum_{h \\in H} \\zeta_n^{\\,g^i h}",
      params: [{ k: "n", values: [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257], v: 17 }],
      coeffs: ({ n }) => periodPolynomial(n, 8),
      why: "Gaussian periods: ζₙ is a primitive n-th root of unity, g generates the units modulo the prime n and H is the subgroup of eighth powers. The eight periods are permuted in a cycle, so the Galois group is C₈. The conductors offered are the primes n ≡ 1 (mod 8); the roots are all real when n ≡ 1 (mod 16) and all non-real otherwise." },
    { id: "affine56", name: "Primitive, order 56", plain: true,
      tex: "x = \\pm s_0 \\pm s_1 \\pm \\dots \\pm s_6, \\qquad s_i^2 = g_i\\,g_{i+1}\\,g_{i+2}\\,g_{i+4}, \\quad g_i = t - \\eta_i",
      params: [{ k: "n", values: [29, 43, 71], v: 29 }, { k: "t", min: -4, max: 4, v: -1 }],
      coeffs: ({ n, t }) => AFFINE[`periods:${n}:${t}`],
      why: "The ηᵢ are the seven Gaussian periods of conductor n, which a cyclic group of order 7 permutes in a cycle (indices are taken modulo 7). The product of sᵢ², sᵢ₊₁² and sᵢ₊₃² is the square of g₀⋯g₆ / gᵢ₊₆, so the signs of the square roots can be chosen with sᵢ·sᵢ₊₁·sᵢ₊₃ = g₀⋯g₆ / gᵢ₊₆ for every i. Exactly eight sign patterns do this, and the eight sums are the roots of an octic with integer coefficients, shown after rescaling x. Its group is C₂³⋊C₇ of order 56: it preserves no blocks, yet it is solvable.",
      caveat: "The polynomial is taken from a table computed to 150 digits. A few members are reducible." },
    { id: "affine168", name: "Primitive, order 168", plain: true,
      tex: "x = \\pm s_0 \\pm s_1 \\pm \\dots \\pm s_6, \\qquad s_i^2 = g_i\\,g_{i+1}\\,g_{i+2}\\,g_{i+4}, \\quad g_i = t - r_i, \\quad r^7 - 14r^5 + 56r^3 - 56r = b",
      params: [{ k: "b", values: [8, 22], v: 8 }, { k: "t", min: -4, max: 4, v: 0 }],
      coeffs: ({ b, t }) => AFFINE[`demoivre:${b}:${t}`],
      why: "The same construction as for order 56, starting from a septic whose group is C₇⋊C₃ of order 21: the rᵢ = 2√2·cos((φ + 2πi)/7) are the roots of a De Moivre septic. The signs are chosen as before, and the eight sums are the roots of an octic whose group is C₂³⋊(C₇⋊C₃) of order 168, the largest primitive solvable group of degree 8.",
      caveat: "The polynomial is taken from a table computed to 150 digits." },
  ];

  // ---- degree 9 ----------------------------------------------------------
  // Small exact helpers.  Polynomials are arrays of coefficients, lowest degree first.
  const pmul = (p, q) => { const r = Array(p.length + q.length - 1).fill(0); p.forEach((a, i) => q.forEach((b, j) => { r[i + j] += a * b; })); return r; };
  const padd = (p, q, k = 1) => { const r = Array(Math.max(p.length, q.length)).fill(0); p.forEach((a, i) => { r[i] += a; }); q.forEach((b, j) => { r[j] += k * b; }); return r; };

  // x-coordinates of the nine points P with 3P = Q = (t, s) on y^2 = x^3 + A x + B, B = s^2 - t^3 - A t:
  // x psi_3^2 - psi_2 psi_4 - t psi_3^2, with the division polynomials psi_n.
  function divisionNonic(A, t, s) {
    const B = s * s - t ** 3 - A * t;
    const psi3 = [-A * A, 12 * B, 6 * A, 0, 3], sq = pmul(psi3, psi3);
    const psi24 = pmul([B, A, 0, 1], [-8 * B * B - A ** 3, -4 * A * B, -5 * A * A, 20 * B, 5 * A, 0, 1]).map((c) => 8 * c);
    return padd(padd(pmul([0, 1], sq), psi24, -1), sq, -t).reverse();
  }

  // The nonic with roots alpha_i + beta_j for the cyclic cubics x^3 - a x^2 - (a+3) x - 1 and
  // x^3 - b x^2 - (b+3) x - 1, exactly: power sums of the sums, then Newton's identities.
  function shanksPair(a, b) {
    const sums = (c) => {                                             // power sums p_0 .. p_9 of the roots
      const [c1, c2, c3] = [BigInt(-c), BigInt(-(c + 3)), -1n];
      const p = [3n, -c1, c1 * c1 - 2n * c2];
      for (let k = 3; k <= 9; k++) p.push(-c1 * p[k - 1] - c2 * p[k - 2] - c3 * p[k - 3]);
      return p;
    };
    const pa = sums(a), pb = sums(b), P = [9n];
    for (let k = 1; k <= 9; k++) {
      let total = 0n, binom = 1n;
      for (let m = 0; m <= k; m++) { total += binom * pa[m] * pb[k - m]; binom = (binom * BigInt(k - m)) / BigInt(m + 1); }
      P.push(total);
    }
    const e = [1n];
    for (let k = 1; k <= 9; k++) {
      let total = 0n;
      for (let i = 1; i <= k; i++) total += (i % 2 ? 1n : -1n) * e[k - i] * P[i];
      e.push(total / BigInt(k));
    }
    return e.map((v, k) => String(k % 2 ? -v : v));
  }

  // Nonics with group C3^2:C4 or C3^2:C8, from a cyclic field of degree 4 or 8 (build_database.primitive_nonic).
  // The coefficients outgrow double precision, so they are tabulated, as strings: "degree:conductor:t".
  const PRIMITIVE9 = {
    "4:5:-1": ["1","0","-5301","-178098","257202","56894301","-241553625","-10912746276","136654038027","-538860201623"], "4:5:0": ["1","0","-81","-408","-918","-5049","-28725","-80406","-110133","-61993"],
    "4:5:1": ["1","0","-45","-270","-810","-1863","-3645","-4860","-3645","-1215"], "4:5:2": ["1","0","-765","-13020","-93690","-438309","-777885","-2502630","-1404765","-5155145"],
    "4:13:-1": ["1","0","-5247","-183954","-1310958","4204593","82642737","-2392678872","14619839787","-52438108375"], "4:13:0": ["1","0","-459","-5076","-13122","-89181","-1380483","-8699886","-25900641","-33027345"],
    "4:13:1": ["1","0","-819","-16770","-106002","25857","1147341","-6534216","23689575","-34684039"], "4:13:2": ["1","0","-3627","-124716","-896886","17786835","-57513723","-5737552974","61690515723","-341827528681"],
    "4:17:-1": ["1","0","-4167","-52632","3154059","32740416","-767349909","-5723145720","48985742736","304912770768"], "4:17:0": ["1","0","-1071","-4104","229311","466236","-10297125","-27542592","-21517164","-4944564"],
    "4:17:1": ["1","0","-1071","-2136","229311","91620","-10459365","-12656736","48622932","5841044"], "4:17:2": ["1","0","-5139","-18180","5843583","21278268","-2078661177","-11013927372","200119212684","1246702243860"],
    "8:17:-1": ["1","0","-69804","-4408098","934866954","64890297378","-4001104351563","-249148554499818","3559674910638663","103826918427786694"], "8:17:0": ["1","0","-9414","-121182","21864330","590837994","-4500821661","-268667136630","-2666116423863","-8055841408532"],
    "8:17:1": ["1","0","-5526","-52170","4601610","16712424","-1084535529","3242117502","15324172227","-50868740834"], "8:17:2": ["1","0","-44640","-946806","520301826","7164282960","-2124766551687","-1206494489754","1719119843638749","2512681715573380"],
    "8:41:-1": ["1","0","-354627","-110676654","6444373284","9618166947960","1620328531099527","-117173628800595576","-62068562282793822057","-7125762976591379385474"], "8:41:0": ["1","0","-33435","-3644817","187119018","52463057517","2371218981735","-150527031878709","-20123386459078293","-915790949911686806"],
    "8:41:1": ["1","0","-62451","-9362721","-350975052","2664497079","-1050512341371","-23563872958851","937078663735989","-400975093854952840"], "8:41:2": ["1","0","-477693","-205360605","-34667393634","-3172886119764","-384403875485823","-73984360284658287","-7944768988805964762","-340462818500708981133"],
  };

  const NONIC_FAMILIES = [
    { id: "cubic-x3", name: "Cubic in x³", tex: "x^9 + a\\,x^6 + b\\,x^3 + c",
      params: [{ k: "a", min: -6, max: 6, v: 0 }, { k: "b", min: -6, max: 6, v: -6 }, { k: "c", min: -6, max: 6, v: 2 }],
      coeffs: ({ a, b, c }) => [1, 0, 0, a, 0, 0, b, 0, 0, c],
      why: "Put u = x³: that is a cubic in u, solved by Cardano's formula, and each of its three roots has three cube roots. The group preserves three blocks of three and has order at most 324; it is much smaller when c is a perfect cube." },
    { id: "pure9", name: "Pure", tex: "x^9 - a",
      params: [{ k: "a", min: -60, max: 60, v: 2 }],
      coeffs: ({ a }) => [1, 0, 0, 0, 0, 0, 0, 0, 0, -a],
      why: "The roots are the nine ninth roots of a. For most a the group is C₉⋊C₆ of order 54: nine rotations of the roots, and the six symmetries of the ninth roots of unity." },
    { id: "compose9", name: "Cubic of a cubic", plain: true,
      tex: "h(x)^3 + a\\,h(x)^2 + b\\,h(x) + c = 0, \\qquad h(x) = x^3 + d\\,x^2 + e\\,x",
      params: [{ k: "a", min: -3, max: 3, v: 0 }, { k: "b", min: -3, max: 3, v: -1 }, { k: "c", min: -3, max: 3, v: -1 },
        { k: "d", min: -3, max: 3, v: 0 }, { k: "e", min: -3, max: 3, v: -1 }],
      coeffs: ({ a, b, c, d, e }) => {
        const h = [0, e, d, 1], h2 = pmul(h, h);
        return padd(padd(padd(pmul(h2, h), h2, a), h, b), [c]).reverse();
      },
      why: "Solve the outer cubic y³ + ay² + by + c = 0 by Cardano's formula, then the three cubics h(x) = y. The nine roots fall into three blocks of three, one for each y. The group is generically S₃≀S₃ of order 1296, the largest solvable group of degree 9." },
    { id: "demoivre9", name: "De Moivre", tex: "x^9 - 9a\\,x^7 + 27a^2x^5 - 30a^3x^3 + 9a^4x - b",
      params: [{ k: "a", min: -3, max: 3, v: 1 }, { k: "b", min: -40, max: 40, v: 3 }],
      coeffs: ({ a, b }) => [1, 0, -9 * a, 0, 27 * a * a, 0, -30 * a ** 3, 0, 9 * a ** 4, -b],
      why: "Solvable for every a and b: x = u + v, where u⁹ and v⁹ are the two roots of t² − bt + a⁹ and uv = a. The group is C₉⋊C₆ of order 54 in general; b = ±1 with a = 1 gives a cyclic nonic.",
      formula: ({ a, b }) => {
        const disc = b * b - 4 * a ** 9;
        const half = (sign) => `\\sqrt[9]{\\frac{${b} ${sign} \\sqrt{${disc}}}{2}}`;
        return `x = ${half("+")} + ${half("-")}`;
      },
      check: ({ a, b }) => {
        const disc = b * b - 4 * a ** 9;
        if (disc < 0) return false;
        const r9 = (z) => Math.sign(z) * Math.pow(Math.abs(z), 1 / 9);
        const v = r9((b + Math.sqrt(disc)) / 2) + r9((b - Math.sqrt(disc)) / 2);
        return Math.abs(v ** 9 - 9 * a * v ** 7 + 27 * a * a * v ** 5 - 30 * a ** 3 * v ** 3 + 9 * a ** 4 * v - b) < 1e-6 * (1 + Math.abs(v) ** 9);
      },
      caveat: "The two ninth roots must be chosen so that their product is a. The family does not guarantee irreducibility." },
    { id: "periods9", name: "Cyclic (C₉)", plain: true, tex: "\\prod_{i=0}^{8}\\bigl(x - \\eta_i\\bigr) = 0, \\qquad \\eta_i = \\sum_{h \\in H} \\zeta_n^{\\,g^i h}",
      params: [{ k: "n", values: [19, 27, 37, 73, 109, 127, 163, 181, 199], v: 19 }],
      coeffs: ({ n }) => periodPolynomial(n, 9),
      why: "Gaussian periods: ζₙ is a primitive n-th root of unity, g generates the units modulo n and H is the subgroup of ninth powers. The nine periods are permuted in a cycle, so the Galois group is C₉ and all roots are real. The conductors offered are 27 and primes n ≡ 1 (mod 9)." },
    { id: "pair9", name: "Two cyclic cubics (C₃²)", plain: true,
      tex: "x = \\alpha + \\beta, \\qquad \\alpha^3 - a\\,\\alpha^2 - (a+3)\\,\\alpha - 1 = 0, \\quad \\beta^3 - b\\,\\beta^2 - (b+3)\\,\\beta - 1 = 0",
      params: [{ k: "a", min: -1, max: 6, v: -1 }, { k: "b", min: -1, max: 6, v: 0 }],
      coeffs: ({ a, b }) => shanksPair(a, b),
      why: "Each of the two cubics has cyclic Galois group C₃ (they are Shanks's simplest cubics, with discriminant (a² + 3a + 9)²). When they define different fields, the nine sums of a root of one and a root of the other are the roots of a nonic with group C₃ × C₃: every symmetry rotates the α and the β independently.",
      caveat: "When the two cubics define the same field (for example a = b, or a = 0 and b = 3) the nonic is reducible." },
    { id: "division9", name: "Three-division (AGL₂(3))", plain: true,
      tex: "x(3P) = t \\quad \\text{on the curve } y^2 = x^3 + A\\,x + B, \\qquad B = s^2 - t^3 - A\\,t",
      params: [{ k: "A", min: -4, max: 4, v: 1 }, { k: "t", min: -3, max: 3, v: 0 }, { k: "s", min: 0, max: 4, v: 1 }],
      coeffs: ({ A, t, s }) => divisionNonic(A, t, s),
      why: "The curve passes through the point Q = (t, s). There are nine points P on it with 3P = Q, and their x-coordinates are the roots of this nonic. Any two of the nine differ by a point of order 3, and those form a plane over the field with three elements, so every symmetry of the roots is an affine map of that plane. The group is AGL₂(3) of order 432 in general: it preserves no blocks, yet it is solvable. Curves with extra symmetry (A = 0 or B = 0) give smaller groups.",
      caveat: "When the curve is singular (4A³ + 27B² = 0) the polynomial degenerates and is reducible." },
    { id: "primitive36", name: "Primitive, order 36", plain: true,
      tex: "x = \\sum_{v \\neq 0} \\theta_v, \\qquad \\theta_v^3 = \\prod_{j} \\gamma_j^{\\,a_j(v)}\\,\\bar\\gamma_j^{\\,b_j(v)}, \\quad \\gamma_j = t + \\eta_j + \\omega",
      params: [{ k: "n", values: [5, 13, 17], v: 5 }, { k: "t", min: -1, max: 2, v: 1 }],
      coeffs: ({ n, t }) => PRIMITIVE9[`4:${n}:${t}`],
      why: "The ηⱼ are the four Gaussian periods of conductor n, permuted in a cycle; ω is a primitive cube root of unity and γ̄ⱼ = t + ηⱼ + ω². The cycle acts on the plane over the field with three elements through a matrix M of order 4, and for each non-zero vector v the exponents (aⱼ, bⱼ) are (1, 2), (2, 1) or (0, 0) according to the first coordinate of M⁻ʲv. The radicands for v and w multiply to the one for v + w times a cube, so the eight cube roots can be chosen consistently; nine choices exist, and the nine sums are the roots of a nonic with integer coefficients, shown after rescaling x. Its group is C₃²⋊C₄ of order 36: it preserves no blocks, yet it is solvable.",
      caveat: "The polynomial is taken from a table computed to 600 digits." },
    { id: "primitive72", name: "Primitive, order 72", plain: true,
      tex: "x = \\sum_{v \\neq 0} \\theta_v, \\qquad \\theta_v^3 = \\prod_{j} \\gamma_j^{\\,a_j(v)}\\,\\bar\\gamma_j^{\\,b_j(v)}, \\quad \\gamma_j = t + \\eta_j + \\omega",
      params: [{ k: "n", values: [17, 41], v: 17 }, { k: "t", min: -1, max: 2, v: 1 }],
      coeffs: ({ n, t }) => PRIMITIVE9[`8:${n}:${t}`],
      why: "The same construction as for order 36, starting from the eight Gaussian periods of conductor n, which a cyclic group of order 8 permutes; it acts on the plane through a matrix of order 8. The nine sums are the roots of a nonic whose group is C₃²⋊C₈ of order 72, the affine group of a line over the field with nine elements. The coefficients are large.",
      caveat: "The polynomial is taken from a table computed to 600 digits." },
  ];

  // ---- degree 10 ---------------------------------------------------------
  // Exact helpers with BigInt (build_database.py has the same constructions).  Polynomials are
  // arrays of coefficients, lowest degree first, until out10 turns them round.
  const big = (p) => p.map((v) => BigInt(v));
  const bmul = (p, q) => { const r = Array(p.length + q.length - 1).fill(0n); p.forEach((a, i) => q.forEach((b, j) => { r[i + j] += a * b; })); return r; };
  const badd = (p, q, k = 1n) => { const r = Array(Math.max(p.length, q.length)).fill(0n); p.forEach((a, i) => { r[i] += a; }); q.forEach((b, j) => { r[j] += k * b; }); return r; };
  const out10 = (p) => p.slice().reverse().map(String);
  const demoivre5 = (a, b) => big([-b, 5 * a * a, 0, -5 * a, 0, 1]);
  const brumer5 = (s, t) => big([t, s, t * t - t - 2 * s - 1, s - t + 3, t - 3, 1]);
  // Emma Lehmer's cyclic quintic with n = u + v sqrt(d), as [P, Q]: the quintic is P + sqrt(d) Q.
  function lehmer5(u, v, d) {
    const D = BigInt(d), mul = (x, y) => [x[0] * y[0] + D * x[1] * y[1], x[0] * y[1] + x[1] * y[0]];
    const n = [BigInt(u), BigInt(v)], n2 = mul(n, n), n3 = mul(n2, n), n4 = mul(n3, n), one = [1n, 0n];
    const comb = (...terms) => [0, 1].map((i) => terms.reduce((sum, [c, x]) => sum + BigInt(c) * x[i], 0n));
    const cs = [one, comb([1, n3], [4, n2], [10, n], [10, one]), comb([1, n4], [5, n3], [11, n2], [15, n], [5, one]),
      comb([-2, n3], [-6, n2], [-10, n], [-10, one]), n2, one];
    return [cs.map((c) => c[0]), cs.map((c) => c[1])];
  }
  const norm10 = (P, Q, d) => out10(badd(bmul(P, P), bmul(Q, Q), BigInt(-d)));       // (P + sqrt(d) Q)(P - sqrt(d) Q)
  function quinticInSquare(g, c = 0) {                                               // g(x^2 - c)
    let out = [0n], power = [1n];
    for (const coefficient of g) { out = badd(out, power, coefficient); power = bmul(power, big([-c, 0, 1])); }
    return out10(out);
  }
  const binomial = (n, k) => { let r = 1n; for (let i = 0; i < k; i++) r = (r * BigInt(n - i)) / BigInt(i + 1); return r; };
  function shifted10(g, d) {                                                         // roots alpha + sqrt(d) and alpha - sqrt(d)
    let P = [0n], Q = [0n];
    for (let k = 0; k < 6; k++) {                                                    // g(x + y) = sum_k t_k(x) y^k
      const t = [];
      for (let i = k; i < 6; i++) t.push(binomial(i, k) * g[i]);
      const w = BigInt(d) ** BigInt(k >> 1);
      if (k % 2 === 0) P = badd(P, t, w); else Q = badd(Q, t, w);
    }
    return norm10(P, Q, d);
  }
  // The decic whose roots are the ten sums of two roots of the monic quintic g: power sums, then Newton's identities.
  function pairSums10(g) {
    const c = g.slice().reverse(), p = [5n];
    for (let k = 1; k <= 10; k++) {
      let total = k <= 5 ? -BigInt(k) * c[k] : 0n;
      for (let i = 1; i < Math.min(k, 6); i++) total -= c[i] * p[k - i];
      p.push(total);
    }
    const P = [10n];
    for (let k = 1; k <= 10; k++) {
      let total = 0n;
      for (let m = 0; m <= k; m++) total += binomial(k, m) * p[m] * p[k - m];
      P.push((total - 2n ** BigInt(k) * p[k]) / 2n);
    }
    const e = [1n];
    for (let k = 1; k <= 10; k++) {
      let total = 0n;
      for (let i = 1; i <= k; i++) total += (i % 2 ? 1n : -1n) * e[k - i] * P[i];
      e.push(total / BigInt(k));
    }
    return e.map((v, k) => String(k % 2 ? -v : v));
  }
  const LEHMER_TEX = "L_n(u) = u^5 + n^2u^4 - (2n^3+6n^2+10n+10)\\,u^3 + (n^4+5n^3+11n^2+15n+5)\\,u^2 + (n^3+4n^2+10n+10)\\,u + 1";
  const BRUMER_TEX = "B_{s,t}(u) = u^5 + (t-3)\\,u^4 + (s-t+3)\\,u^3 + (t^2-t-2s-1)\\,u^2 + s\\,u + t";
  const FIELDS10 = [2, 3, 5, 6, 7, -1, -2, -3];

  const DECIC_FAMILIES = [
    { id: "quad-x5", name: "Quadratic in x⁵", tex: "x^{10} + a\\,x^5 + b",
      params: [{ k: "a", min: -9, max: 9, v: -2 }, { k: "b", min: -9, max: 9, v: -2 }],
      coeffs: ({ a, b }) => [1, 0, 0, 0, 0, a, 0, 0, 0, 0, b],
      why: "Put u = x⁵: that is a quadratic in u, and each of its two roots has five fifth roots. The roots fall into two blocks of five, and the group has order at most 200." },
    { id: "pure10", name: "Pure", tex: "x^{10} - a",
      params: [{ k: "a", min: -60, max: 60, v: 2 }],
      coeffs: ({ a }) => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -a],
      why: "The roots are the ten tenth roots of a. For most a the group is F₂₀×C₂ of order 40: ten rotations of the roots, and the four symmetries of the tenth roots of unity." },
    { id: "demoivre-x2", name: "De Moivre quintic in x²", tex: "x^{10} - 5a\\,x^6 + 5a^2x^2 - b",
      params: [{ k: "a", min: -4, max: 4, v: 1, skip: [0] }, { k: "b", min: -20, max: 20, v: 3 }],
      coeffs: ({ a, b }) => quinticInSquare(demoivre5(a, b)),
      why: "u = x² satisfies De Moivre's quintic, which is solvable for every a and b: u = s + a/s, where s⁵ is a root of t² − bt + a⁵. Then x = ±√u. The roots fall into five blocks of two, and the group is generically C₂≀F₂₀ of order 640, the largest solvable group of that kind." },
    { id: "demoivre10", name: "De Moivre", tex: "x^{10} - 10a\\,x^8 + 35a^2x^6 - 50a^3x^4 + 25a^4x^2 - 2a^5 - b",
      params: [{ k: "a", min: -3, max: 3, v: 1, skip: [0] }, { k: "b", min: -30, max: 30, v: 4 }],
      coeffs: ({ a, b }) => [1, 0, -10 * a, 0, 35 * a * a, 0, -50 * a ** 3, 0, 25 * a ** 4, 0, -2 * a ** 5 - b],
      why: "Solvable for every a and b: x = u + a/u, where u¹⁰ is a root of t² − bt + a¹⁰. The group is F₂₀×C₂ of order 40 in general; a few special values give the smaller group F₂₀ (for example a = 1, b = 3).",
      formula: ({ a, b }) => {
        const disc = b * b - 4 * a ** 10;
        const half = (sign) => `\\sqrt[10]{\\frac{${b} ${sign} \\sqrt{${disc}}}{2}}`;
        return `x = ${half("+")} + ${half("-")}`;
      },
      check: ({ a, b }) => {
        const disc = b * b - 4 * a ** 10;
        if (disc < 0 || a < 0) return false;
        const hi = (b + Math.sqrt(disc)) / 2, lo = (b - Math.sqrt(disc)) / 2;
        if (hi <= 0 || lo <= 0) return false;
        const v = Math.pow(hi, 0.1) + Math.pow(lo, 0.1);
        const f = v ** 10 - 10 * a * v ** 8 + 35 * a * a * v ** 6 - 50 * a ** 3 * v ** 4 + 25 * a ** 4 * v * v - 2 * a ** 5 - b;
        return Math.abs(f) < 1e-6 * (1 + Math.abs(v) ** 10);
      },
      caveat: "The two tenth roots must be chosen so that their product is a. The family does not guarantee irreducibility." },
    { id: "periods10", name: "Cyclic (C₁₀)", plain: true, tex: "\\prod_{i=0}^{9}\\bigl(x - \\eta_i\\bigr) = 0, \\qquad \\eta_i = \\sum_{h \\in H} \\zeta_n^{\\,g^i h}",
      params: [{ k: "n", values: [11, 31, 41, 61, 71, 101, 131, 151, 181, 191], v: 11 }],
      coeffs: ({ n }) => periodPolynomial(n, 10),
      why: "Gaussian periods: ζₙ is a primitive n-th root of unity, g generates the units modulo n and H is the subgroup of tenth powers. The ten periods are permuted in a cycle, so the Galois group is C₁₀. The conductors offered are the primes that leave remainder 1 on division by 10; for n = 11 the periods are the primitive 11th roots of unity themselves." },
    { id: "cyclic-x2", name: "Cyclic quintic in x²", plain: true, tex: `L_n(x^2 - c) = 0, \\qquad ${LEHMER_TEX}`,
      params: [{ k: "n", min: -4, max: 4, v: 0 }, { k: "c", min: -4, max: 4, v: 1 }],
      coeffs: ({ n, c }) => quinticInSquare(lehmer5(n, 0, 1)[0], c),
      why: "Lₙ is Emma Lehmer's quintic, whose Galois group is cyclic of order 5 for every n. If u is one of its roots, x = ±√(u + c). The roots fall into five blocks of two that are permuted in a cycle, and the group is generically C₂≀C₅ of order 160." },
    { id: "cyclic-quadratic", name: "Cyclic quintic over ℚ(√d)", plain: true,
      tex: `L_n(x)\\,L_{\\bar n}(x) = 0, \\qquad n = a + b\\sqrt{d},\\ \\ \\bar n = a - b\\sqrt{d}, \\qquad ${LEHMER_TEX}`,
      params: [{ k: "a", min: -2, max: 2, v: 0 }, { k: "b", min: 1, max: 2, v: 1 }, { k: "d", values: FIELDS10, v: 2 }],
      coeffs: ({ a, b, d }) => norm10(...lehmer5(a, b, d), d),
      why: "Emma Lehmer's quintic Lₙ is cyclic over any field that contains n. Here n lies in a quadratic field, and the product of the quintic with its conjugate has rational coefficients. The roots fall into two blocks of five, each rotated on its own: the group is C₅≀C₂ of order 50." },
    { id: "dihedral-quadratic", name: "Dihedral quintic over ℚ(√d)", plain: true,
      tex: `B_{s,t}(x)\\,B_{\\bar s,t}(x) = 0, \\qquad s = a + \\sqrt{d},\\ \\ \\bar s = a - \\sqrt{d}, \\qquad ${BRUMER_TEX}`,
      params: [{ k: "a", min: -2, max: 2, v: 0 }, { k: "t", min: -2, max: 2, v: 1 }, { k: "d", values: FIELDS10, v: 2 }],
      coeffs: ({ a, t, d }) => norm10(brumer5(a, t), big([0, 1, -2, 1]), d),
      why: "Brumer's quintic has dihedral Galois group D₅ for general s and t, over any field. With s in a quadratic field, the product of the quintic with its conjugate has rational coefficients. The roots fall into two blocks of five; the group is generically D₅≀C₂ of order 200.",
      caveat: "Some choices of a and t give a reducible polynomial." },
    { id: "demoivre-quadratic", name: "De Moivre quintic over ℚ(√d)", tex: "\\bigl(x^5 - 5a\\,x^3 + 5a^2x - b\\bigr)^2 - d",
      params: [{ k: "a", min: -2, max: 2, v: 1, skip: [0] }, { k: "b", min: -3, max: 3, v: 1 }, { k: "d", values: FIELDS10, v: 2 }],
      coeffs: ({ a, b, d }) => norm10(demoivre5(a, b), [-1n], d),
      why: "The product of De Moivre's quintic with constant term b + √d and its conjugate: x = s + a/s, where s⁵ is a root of t² − (b ± √d)t + a⁵. The roots fall into two blocks of five; the group has order 400 in general." },
    { id: "dihedral10", name: "Dihedral (D₁₀)", plain: true, tex: `x = \\alpha \\pm \\sqrt{d}, \\qquad B_{s,t}(\\alpha) = 0, \\qquad ${BRUMER_TEX}`,
      params: [{ k: "s", min: -2, max: 2, v: 0 }, { k: "t", min: -2, max: 2, v: 1 }, { k: "d", values: FIELDS10, v: 2 }],
      coeffs: ({ s, t, d }) => shifted10(brumer5(s, t), d),
      why: "α is a root of Brumer's quintic, whose Galois group is D₅ in general. Adding and subtracting √d gives ten numbers with both kinds of blocks: five pairs α ± √d, and two sets of five. The group is D₅×C₂ = D₁₀ of order 20.",
      caveat: "Some choices of s and t give a reducible polynomial." },
    { id: "pairsum10", name: "Sums of two roots (F₂₀)", plain: true,
      tex: "x = \\alpha_i + \\alpha_j \\ \\ (i < j), \\qquad \\alpha^5 - 5a\\,\\alpha^3 + 5a^2\\alpha - b = 0",
      params: [{ k: "a", min: -2, max: 2, v: 1, skip: [0] }, { k: "b", min: -12, max: 12, v: 3 }],
      coeffs: ({ a, b }) => pairSums10(demoivre5(a, b)),
      why: "De Moivre's quintic has the Frobenius group F₂₀ as its Galois group. The ten sums of two of its roots are permuted transitively, so they are the roots of a decic with the same group, now acting on ten things.",
      caveat: "When the quintic is reducible, so is the decic." },
  ];
  const FAMILIES = { 5: QUINTIC_FAMILIES, 6: SEXTIC_FAMILIES, 7: SEPTIC_FAMILIES, 8: OCTIC_FAMILIES, 9: NONIC_FAMILIES, 10: DECIC_FAMILIES };

  let generateReady = false, pending = 0, timer = 0;

  function openFamily(fam) {
    const picker = $("#families"), body = $("#family-body");
    for (const b of picker.children) b.setAttribute("aria-pressed", String(b.dataset.id === fam.id));
    const values = Object.fromEntries(fam.params.map((p) => [p.k, p.v]));
    const poly = el("div", { class: "math-row hero" }, el("div", { class: "math" }));
    const verdict = el("div", { class: "gen-verdict", "aria-live": "polite" });
    const sliders = el("div", { class: "sliders" });

    const update = () => {
      const coeffs = fam.coeffs(values).map(String);
      $(".math", poly).replaceChildren(math(previewTex(coeffs), true));
      verdict.replaceChildren(el("p", { class: "hint", text: "Checking…" }));
      clearTimeout(timer);
      const mine = ++pending;
      timer = setTimeout(async () => {
        let d;
        try {
          const r = await fetch("/api/solve", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ coeffs }) });
          d = await r.json();
        } catch (_) { d = { ok: false, error: "Could not reach the server." }; }
        if (mine !== pending) return;
        verdict.replaceChildren(...summary(fam, values, coeffs, d));
      }, 220);
    };

    for (const p of fam.params) {
      const show = (v) => String(v).replace("-", "−");
      const out = el("output", { text: show(p.v) });
      const input = p.values
        ? el("input", { type: "range", min: 0, max: p.values.length - 1, value: p.values.indexOf(p.v), step: 1, "aria-label": `Parameter ${p.k}` })
        : el("input", { type: "range", min: p.min, max: p.max, value: p.v, step: 1, "aria-label": `Parameter ${p.k}` });
      input.addEventListener("input", () => {
        let v = Number(input.value);
        if (p.values) {
          v = p.values[v];
        } else if (p.skip && p.skip.includes(v)) {
          v += v >= values[p.k] ? 1 : -1;                       // step over excluded values
          input.value = v;
        }
        values[p.k] = v;
        out.textContent = show(v);
        update();
      });
      sliders.append(el("label", { class: "slider" }, el("span", { class: "pname" }, `Parameter ${p.k}`, out), input));
    }
    const head = el("p", { class: "prose" });
    head.append(math(fam.plain ? fam.tex : fam.tex + " = 0"));
    body.replaceChildren(head, el("p", { class: "prose", text: fam.why }), sliders, poly, verdict);
    update();
  }

  function showFamilies(degree) {
    const picker = $("#families");
    picker.replaceChildren();
    for (const fam of FAMILIES[degree]) {
      picker.append(el("button", { class: "seg", type: "button", "data-id": fam.id, "aria-pressed": "false", text: fam.name, onclick: () => openFamily(fam) }));
    }
    openFamily(FAMILIES[degree][0]);
  }

  function initGenerate() {
    if (generateReady) return;
    generateReady = true;
    degreeSwitch($("#gen-degree"), showFamilies);
    showFamilies(5);
  }

  function summary(fam, values, coeffs, d) {
    if (!d.ok) return [el("p", { class: "error", text: d.error || "The check failed." })];
    const out = [];
    const line = el("p", { class: "gen-status " + (d.solvable ? "ok" : "fail") });
    const reals = `${d.real_root_count} real root${d.real_root_count === 1 ? "" : "s"}`;
    if (!d.solvable) {
      line.append("✕ The solver reports this member as not solvable. Please report these parameters.");
    } else if (d.kind === "reducible") {
      line.append("✓ Solvable by radicals · reducible: ", math(d.factorisation));
    } else {
      line.append("✓ Verified solvable by radicals · irreducible · Galois group ", math(d.group.latex),
        d.degree >= 6 ? ` of order ${d.group.order} · ${reals}` : ` · ${reals}`);
    }
    out.push(line);
    if (d.kind === "radical") {
      out.push(el("h3", { text: "One radical solution" }));
      if (fam.formula && d.closed_form && fam.check(values)) out.push(mathRow(fam.formula(values)));
      else if (d.closed_form) out.push(mathRow(`x = ${d.closed_form}`));
      else {
        out.push(mathRow(`x_0 = ${d.formula[0].rhs},\\qquad ${d.terms[0].name} = ${d.terms[0].latex}`));
        out.push(el("p", { class: "hint", text: "All five roots are real, so the fifth roots are complex. The full analysis lists every term." }));
      }
    } else if (d.kind === "septic") {
      out.push(el("h3", { text: "One radical solution" }));
      if (fam.formula && d.closed_form && fam.check(values)) out.push(mathRow(fam.formula(values)));
      else if (d.closed_form) out.push(mathRow(`x = ${d.closed_form}`));
      else {
        out.push(mathRow(`x_0 = ${d.formula[0].rhs}`));
        out.push(mathRow(`${d.terms[0].name} = ${d.terms[0].latex}`));
        out.push(el("p", { class: "hint", text: d.cubic
          ? "The other terms have the same shape; the w are the roots of a cubic. The full analysis lists everything."
          : "The full analysis lists every term." }));
      }
    } else if ((d.kind === "nonic" || d.kind === "decic") && fam.formula && fam.check(values)) {
      out.push(el("h3", { text: "One radical solution" }), mathRow(fam.formula(values)));
    } else if (d.kind === "nonic" && d.structure === "affine") {
      out.push(el("h3", { text: "One radical solution" }));
      out.push(mathRow(`${d.lines[0].lhs} = ${d.lines[0].rhs}`));
      out.push(rich(d.summary + " The full analysis writes out every $T_k$ and $R_k$."));
    } else if (d.kind === "sextic" || d.kind === "octic" || d.kind === "nonic" || d.kind === "decic") {
      out.push(el("h3", { text: "One radical solution" }));
      const first = d.lines[0];
      out.push(mathRow(`${first.lhs} = ${first.rhs}`));
      // the definitions the first root uses, directly or through another definition
      const used = [];
      let text = first.rhs;
      for (let grew = true; grew;) {
        grew = false;
        for (const t of d.where) {
          if (!used.includes(t) && text.includes(t.name)) { used.push(t); text += " " + t.latex; grew = true; }
        }
      }
      if (d.inner) {
        const note = el("p", { class: "hint" });
        note.append("where ", math("s_k = \\sqrt{b_k}"), " and ", math("b_0, \\dots, b_6"), " are the roots of ", math(`${d.inner.polynomial} = 0`),
          ", a septic with Galois group ", math(d.inner.group), ". The full analysis writes them out with seventh roots.");
        out.push(note);
      } else if (used.length) {
        out.push(el("p", { class: "hint", text: "where" }));
        for (const t of d.where.filter((w) => used.includes(w))) out.push(mathRow(`${t.name} = ${t.latex}`));
      }
    }
    if (fam.caveat) out.push(el("p", { class: "hint", text: fam.caveat }));
    const copy = el("button", { class: "ghost wide", type: "button", text: "Copy polynomial" });
    copy.addEventListener("click", async () => {
      const text = previewTex(coeffs).replace(/\\frac\{(-?\d+)\}\{(\d+)\}/g, "($1/$2)").replace(/\{|\}/g, "");
      try { await navigator.clipboard.writeText(text); copy.textContent = "Copied"; } catch (_) { copy.textContent = "Copy failed"; }
      setTimeout(() => (copy.textContent = "Copy polynomial"), 1400);
    });
    out.push(el("div", { class: "gen-actions" },
      el("button", { class: "primary", type: "button", text: "Full analysis", onclick: () => analyse(coeffs) }), copy));
    return out;
  }

  // ------------------------------------------------------------ search
  const GROUP_LABEL = {
    C5: "C₅", D5: "D₅", F20: "F₂₀", A5: "A₅", S5: "S₅",
    C6: "C₆", S3: "S₃", D6: "D₆", A4: "A₄", G18: "C₃×S₃", A4xC2: "A₄×C₂", S4p: "S₄⁺", S4m: "S₄⁻", G36m: "S₃×S₃",
    G36p: "3²:4", S4xC2: "S₄×C₂", PSL2F5: "PSL₂(5)", G72: "S₃≀S₂", PGL2F5: "PGL₂(5)", A6: "A₆", S6: "S₆",
    C7: "C₇", D7: "D₇", F21: "C₇⋊C₃", F42: "F₄₂", PSL32: "PSL₃(2)", A7: "A₇", S7: "S₇",
  };
  const UNSOLVABLE = new Set(["A5", "S5", "PSL2F5", "PGL2F5", "A6", "S6", "PSL32", "A7", "S7", "8T37", "8T43", "8T48", "8T49", "8T50",
    "9T27", "9T32", "9T33", "9T34",
    ...[7, 11, 12, 13, 22, 26, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45].map((t) => `10T${t}`)]);
  const SEARCH = {
    5: {
      groups: [["any", "Any"], ["solvable", "Solvable (C₅, D₅ or F₂₀)"], ["C5", "C₅ · splitting field of degree 5"],
        ["D5", "D₅ · degree 10"], ["F20", "F₂₀ · degree 20"], ["A5", "A₅ · degree 60"], ["S5", "S₅ · degree 120 (sample)"],
        ["unsolvable", "Not solvable (A₅ or S₅)"]],
      reals: ["1", "3", "5"],
      extra: { key: "nested", label: "Radical form",
        options: [["any", "Any"], ["no", "No nested square roots"], ["yes", "Nested square roots"]] },
      presets: [
        { label: "Five real roots", set: { group: "any", real: "5", sort: "height" } },
        { label: "Galois group A₅", set: { group: "A5", sort: "height" } },
        { label: "Solvable, no rational roots", set: { group: "solvable", sort: "height" } },
        { label: "Small coefficients, complicated radicals", set: { group: "solvable", sort: "complex", maxh: 2 } },
        { label: "Splitting field of degree 20", set: { group: "F20", sort: "height" } },
        { label: "Cyclic, C₅", set: { group: "C5", sort: "height" } },
      ],
      top: "S₅",
    },
    6: {
      groups: [["any", "Any"], ["solvable", "Solvable (12 groups)"], ["C6", "C₆ · order 6"], ["S3", "S₃ · order 6"],
        ["D6", "D₆ · order 12"], ["A4", "A₄ · order 12"], ["G18", "C₃×S₃ · order 18"], ["A4xC2", "A₄×C₂ · order 24"],
        ["S4p", "S₄⁺ · order 24"], ["S4m", "S₄⁻ · order 24"], ["G36m", "S₃×S₃ · order 36"], ["G36p", "3²:4 · order 36"],
        ["S4xC2", "S₄×C₂ · order 48"], ["G72", "S₃≀S₂ · order 72"], ["PSL2F5", "PSL₂(5) · order 60"],
        ["PGL2F5", "PGL₂(5) · order 120"], ["A6", "A₆ · order 360"], ["S6", "S₆ · order 720 (sample)"],
        ["unsolvable", "Not solvable (4 groups)"]],
      reals: ["0", "2", "4", "6"],
      extra: { key: "structure", label: "Block structure",
        options: [["any", "Any"], ["triples", "Two blocks of three (quadratic subfield)"], ["pairs", "Three blocks of two (cubic subfield)"]] },
      presets: [
        { label: "Six real roots", set: { group: "any", real: "6", sort: "height" } },
        { label: "Galois group A₆", set: { group: "A6", sort: "height" } },
        { label: "PGL₂(5), acting like S₅", set: { group: "PGL2F5", sort: "height" } },
        { label: "Cyclic, C₆", set: { group: "C6", sort: "height" } },
        { label: "Solvable with a cubic subfield", set: { group: "solvable", extra: "pairs", sort: "height" } },
        { label: "Small coefficients, complicated radicals", set: { group: "solvable", sort: "complex", maxh: 1 } },
      ],
      top: "S₆",
    },
    7: {
      groups: [["any", "Any"], ["solvable", "Solvable (C₇, D₇, C₇⋊C₃ or F₄₂)"], ["C7", "C₇ · order 7"], ["D7", "D₇ · order 14"],
        ["F21", "C₇⋊C₃ · order 21"], ["F42", "F₄₂ · order 42"], ["PSL32", "PSL₃(2) · order 168"], ["A7", "A₇ · order 2520"],
        ["S7", "S₇ · order 5040 (sample)"], ["unsolvable", "Not solvable (PSL₃(2), A₇ or S₇)"]],
      reals: ["1", "3", "5", "7"],
      extra: { key: "cubic", label: "Radical form",
        options: [["any", "Any"], ["no", "Square roots inside the seventh roots"], ["yes", "Cube roots as well"]] },
      presets: [
        { label: "Seven real roots", set: { group: "any", real: "7", sort: "height" } },
        { label: "Fano plane: PSL₃(2)", set: { group: "PSL32", sort: "height" } },
        { label: "Galois group A₇", set: { group: "A7", sort: "height" } },
        { label: "Dihedral, D₇", set: { group: "D7", sort: "height" } },
        { label: "Cyclic, C₇", set: { group: "C7", sort: "height" } },
        { label: "Solvable, simplest radicals", set: { group: "solvable", sort: "simple" } },
      ],
      top: "S₇",
    },
    8: {
      // the individual groups are added from the statistics, which know the 50 names
      groups: [["any", "Any"], ["solvable", "Solvable (45 groups)"], ["unsolvable", "Not solvable (5 groups)"]],
      reals: ["0", "2", "4", "6", "8"],
      extra: { key: "structure", label: "Block structure",
        options: [["any", "Any"], ["pairs", "Four blocks of two (quartic subfield)"], ["quads", "Two blocks of four (quadratic subfield)"],
          ["primitive", "No blocks (primitive)"]] },
      presets: [
        { label: "Eight real roots", set: { group: "any", real: "8", sort: "height" } },
        { label: "Primitive and solvable", set: { group: "solvable", extra: "primitive", sort: "height" } },
        { label: "PSL₂(7) on eight points", set: { group: "8T37", sort: "height" } },
        { label: "Galois group A₈", set: { group: "8T49", sort: "height" } },
        { label: "Cyclic, C₈", set: { group: "8T1", sort: "height" } },
        { label: "Quaternion group", set: { group: "8T5", sort: "height" } },
      ],
      top: "S₈",
    },
    9: {
      // the individual groups are added from the statistics, which know the 34 names
      groups: [["any", "Any"], ["solvable", "Solvable (30 groups)"], ["unsolvable", "Not solvable (4 groups)"]],
      reals: ["1", "3", "5", "7", "9"],
      extra: { key: "structure", label: "Block structure",
        options: [["any", "Any"], ["triples", "Three blocks of three (cubic subfield)"], ["primitive", "No blocks (primitive)"]] },
      presets: [
        { label: "Nine real roots", set: { group: "any", real: "9", sort: "height" } },
        { label: "Primitive and solvable", set: { group: "solvable", extra: "primitive", sort: "height" } },
        { label: "PSL₂(8) on nine points", set: { group: "9T27", sort: "height" } },
        { label: "Galois group A₉", set: { group: "9T33", sort: "height" } },
        { label: "Cyclic, C₉", set: { group: "9T1", sort: "height" } },
        { label: "Mathieu group M₉", set: { group: "9T14", sort: "height" } },
      ],
      top: "S₉",
    },
    10: {
      // the individual groups are added from the statistics, which know the 45 names
      groups: [["any", "Any"], ["solvable", "Solvable (24 groups)"], ["unsolvable", "Not solvable (21 groups)"]],
      reals: ["0", "2", "4", "6", "8", "10"],
      extra: { key: "structure", label: "Block structure",
        options: [["any", "Any"], ["pairs", "Five blocks of two (quintic subfield)"], ["halves", "Two blocks of five (quadratic subfield)"],
          ["primitive", "No blocks (primitive)"]] },
      presets: [
        { label: "Ten real roots", set: { group: "any", real: "10", sort: "height" } },
        { label: "Solvable, two blocks of five", set: { group: "solvable", extra: "halves", sort: "height" } },
        { label: "Primitive", set: { group: "any", extra: "primitive", sort: "height" } },
        { label: "Galois group A₁₀", set: { group: "10T44", sort: "height" } },
        { label: "Cyclic, C₁₀", set: { group: "10T1", sort: "height" } },
        { label: "Mathieu group M₁₀", set: { group: "10T31", sort: "height" } },
      ],
      top: "S₁₀",
    },
  };
  let searchReady = false, searchDegree = 5, offset = 0, searchId = 0, topAllReal = 0;

  function query(extra = {}) {
    const form = $("#filters"), conf = SEARCH[searchDegree];
    const params = new URLSearchParams({
      degree: searchDegree, group: form.group.value, real: form.real.value, sort: form.sort.value, maxh: form.maxh.value,
      [conf.extra.key]: form.extra.value, extras: form.extras.checked ? 1 : 0, ...extra });
    return fetch("/api/search?" + params).then((r) => r.json());
  }

  function polyCard(item) {
    const coeffs = [1, ...item.c];
    const solvable = !UNSOLVABLE.has(item.g);
    const badges = el("span", { class: "badges" },
      el("span", { class: "badge " + (solvable ? "yes" : "no"), text: `${GROUP_LABEL[item.g]} · ${solvable ? "solvable" : "not solvable"}` }),
      el("span", { class: "badge", text: `${item.r} real` }));
    if (item.x) badges.append(el("span", { class: "badge", text: item.f || "family" }));
    return el("button", { class: "poly-card", type: "button", title: "Analyse this polynomial", onclick: () => analyse(coeffs) },
      el("span", { class: "poly" }, math(polyTex(coeffs))), badges);
  }

  async function runSearch(append = false) {
    const mine = ++searchId;
    if (!append) offset = 0;
    const d = await query({ offset, limit: 24 }).catch(() => ({ ok: false }));
    if (mine !== searchId) return;
    const grid = $("#search-results"), count = $("#search-count"), more = $("#search-more");
    if (!d.ok) { count.textContent = d.error || "Search failed."; return; }
    if (!append) grid.replaceChildren();
    d.items.forEach((item) => grid.append(polyCard(item)));
    offset += d.items.length;
    const top = SEARCH[searchDegree].top;
    const sampleNote = ["S5", "S6", "S7", "8T50", "9T34", "any", "unsolvable"].includes($("#filters").group.value)
      ? (topAllReal ? ` ${top} is represented by its all-real-root members and a small sample.` : ` ${top} is represented by a small sample.`) : "";
    count.textContent = d.count ? `${fmt(d.count)} stored polynomial${d.count === 1 ? " matches" : "s match"}.${sampleNote} Click ${d.count === 1 ? "it" : "one"} to analyse it.`
      : "Nothing in the database matches these filters.";
    more.hidden = offset >= d.count;
  }

  function fillSelect(select, options) {
    select.replaceChildren(...options.map(([value, text]) => el("option", { value, text })));
  }

  async function loadStats() {
    const mine = searchDegree, conf = SEARCH[mine], form = $("#filters");
    const table = $("#stats"), groupTable = $("#group-table");
    table.replaceChildren();
    groupTable.replaceChildren();
    $("#group-table-title").hidden = true;
    const s = await fetch(`/api/stats?degree=${mine}`).then((r) => r.json()).catch(() => ({ ok: false }));
    if (mine !== searchDegree) return;
    if (!s.ok || !s.rows.length) { $("#search-intro").textContent = "The database has not been built (run build_database.py)."; return; }
    const last = s.rows[s.rows.length - 1];
    const kind = KIND[mine][0];
    form.maxh.max = s.height; form.maxh.value = s.height; $("#maxh-out").textContent = s.height;
    $("#extras-wrap").hidden = !s.extras;
    form.extras.checked = true;
    const topKey = { 8: "8T50", 9: "9T34", 10: "10T45" }[mine] || `S${mine}`;
    const top = last[topKey];
    topAllReal = s.top_all_real;
    if (mine >= 8) {                                              // menu and badge names for the 50 (or 34) groups
      for (const g of s.groups) GROUP_LABEL[g.name] = g.text;
      const keep = form.group.value;
      fillSelect(form.group, [...conf.groups, ...s.groups.filter((g) => g.stored)
        .map((g) => [g.name, `${g.text}${g.text === g.name ? "" : " · " + g.name} · order ${fmt(g.order)}${g.name === topKey ? " (sample)" : ""}`])]);
      form.group.value = keep;
    }
    $("#search-intro").textContent =
      `Every monic ${kind} with integer coefficients between −${s.height} and ${s.height} has been classified: ${fmt(last.total)} polynomials. `
      + `The ${fmt(last.total - last.reducible - top)} irreducible ones whose Galois group is smaller than ${conf.top} are all stored here, `
      + (topAllReal ? `together with ${conf.top} ${kind}s whose roots are all real and a small sample of the rest.`
        : `together with a small sample of ${conf.top} ${kind}s (none in this range has ${{ 7: "seven", 8: "eight", 9: "nine", 10: "ten" }[mine]} real roots).`)
      + (!s.extras ? "" : mine === 7
        ? ` Solvable ${kind}s are rare in that range, so ${fmt(s.extras)} members of the generator families with larger coefficients are stored as well; they are marked with their family.`
        : ` Some of the ${s.groups.length} groups do not occur in that range, so ${fmt(s.extras)} polynomials with larger coefficients are stored as well: members of the generator families and one or two examples of each missing group. They are marked.`);
    $("#stats-intro").textContent =
      `Counts for monic ${kind}s with every |aᵢ| ≤ H. Almost every irreducible ${kind} has the full group ${conf.top}.`;

    const columns = {
      5: [["H", "H"], ["Polynomials", "total"], ["Reducible", "reducible"], ["S₅", "S5"], ["A₅", "A5"], ["F₂₀", "F20"], ["D₅", "D5"], ["C₅", "C5"]],
      6: [["H", "H"], ["Polynomials", "total"], ["Reducible", "reducible"], ["S₆", "S6"], ["A₆", "A6"], ["PGL₂(5)", "PGL2F5"], ["PSL₂(5)", "PSL2F5"], ["Solvable", "solvable"]],
      7: [["H", "H"], ["Polynomials", "total"], ["Reducible", "reducible"], ["S₇", "S7"], ["A₇", "A7"], ["PSL₃(2)", "PSL32"], ["F₄₂", "F42"], ["C₇⋊C₃", "F21"], ["D₇", "D7"], ["C₇", "C7"]],
      8: [["H", "H"], ["Polynomials", "total"], ["Reducible", "reducible"], ["S₈", "8T50"], ["A₈", "8T49"], ["AGL₃(2)", "8T48"], ["PGL₂(7)", "8T43"], ["PSL₂(7)", "8T37"], ["Solvable", "solvable"]],
      9: [["H", "H"], ["Polynomials", "total"], ["Reducible", "reducible"], ["S₉", "9T34"], ["A₉", "9T33"], ["PΓL₂(8)", "9T32"], ["PSL₂(8)", "9T27"], ["Solvable", "solvable"]],
      10: [["H", "H"], ["Polynomials", "total"], ["Reducible", "reducible"], ["S₁₀", "10T45"], ["A₁₀", "10T44"], ["S₅≀C₂", "10T43"], ["C₂≀S₅", "10T39"], ["Solvable", "solvable"]],
    }[mine];
    table.append(el("thead", {}, el("tr", {}, ...columns.map(([h]) => el("th", { text: h })), el("th", { text: "Solvable share of irreducible" }))));
    const body = el("tbody");
    for (const r of s.rows) {
      const irreducible = r.total - r.reducible;
      const share = r.solvable ? `1 in ${fmt(Math.round(irreducible / r.solvable))}` : "none";
      body.append(el("tr", {}, ...columns.map(([, key]) => el("td", { text: fmt(r[key]) })), el("td", { text: share })));
    }
    table.append(body);

    if (s.groups) {
      $("#group-table-title").hidden = false;
      $("#group-table-title").textContent = `The ${s.groups.length} transitive groups of degree ${mine}, for |aᵢ| ≤ ${s.height}`;
      groupTable.append(el("thead", {}, el("tr", {}, ...["Group", "Label", "Order", "Solvable", KIND[mine][1]].map((h) => el("th", { text: h })))));
      const gb = el("tbody");
      for (const g of s.groups) {
        gb.append(el("tr", {}, el("td", {}, math(g.latex)), el("td", { text: `${mine}T${g.t}` }), el("td", { text: fmt(g.order) }),
          el("td", {}, el("span", { class: "flag " + (g.solvable ? "yes" : "no"), text: g.solvable ? "✓ yes" : "– no" })),
          el("td", { text: fmt(g.count) })));
      }
      groupTable.append(gb);
    }
  }

  function setSearchDegree(n) {
    searchDegree = n;
    const conf = SEARCH[n], form = $("#filters"), presets = $("#presets");
    fillSelect(form.group, conf.groups);
    fillSelect(form.real, [["any", "Any"], ...conf.reals.map((r) => [r, r])]);
    fillSelect(form.extra, conf.extra.options);
    $("#extra-label").textContent = conf.extra.label;
    form.sort.value = "height";
    for (const opt of form.sort.options) opt.hidden = opt.disabled = n >= 8 && opt.value !== "height";   // no complexity measure is stored for octics and nonics
    presets.replaceChildren();
    for (const p of conf.presets) {
      presets.append(el("button", { class: "chip", type: "button", text: p.label, onclick: () => {
        const set = { group: "any", real: "any", extra: "any", sort: "height", maxh: form.maxh.max, ...p.set };
        for (const [k, v] of Object.entries(set)) form[k].value = v;
        $("#maxh-out").textContent = form.maxh.value;
        runSearch();
      } }));
    }
    $("#search-results").replaceChildren();
    loadStats().then(() => { if (searchDegree === n) runSearch(); });
  }

  function initSearch() {
    if (searchReady) return;
    searchReady = true;
    const form = $("#filters");
    degreeSwitch($("#search-degree"), setSearchDegree);
    form.addEventListener("input", () => { $("#maxh-out").textContent = form.maxh.value; runSearch(); });
    form.addEventListener("submit", (e) => e.preventDefault());
    $("#search-more").addEventListener("click", () => runSearch(true));
    $("#random-match").addEventListener("click", async () => {
      const d = await query({ random: 1 }).catch(() => ({ ok: false }));
      if (d.ok && d.items.length) analyse([1, ...d.items[0].c]);
    });
    setSearchDegree(5);
  }

  document.addEventListener("qs:view", (e) => {
    if (e.detail === "generate") initGenerate();
    if (e.detail === "search") initSearch();
  });
  // a view opened directly by its #hash is shown before this script runs
  if (!$("#view-generate").hidden) initGenerate();
  if (!$("#view-search").hidden) initSearch();
})();
