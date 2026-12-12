// Interactive view of the Galois group acting on the root labels x0, x1, ...
// Quintics: the group is one of five, built here from the maps i -> a i + b.
// Every other degree: the server works out which permutations of the listed
// roots belong to the group and sends generators, elements and block systems.
(() => {
  "use strict";
  const { el, svg, math, rich, SUB } = window.QS;

  const range = (n) => Array.from({ length: n }, (_, i) => i);
  const compose = (g, h) => h.map((i) => g[i]);                       // g after h
  const same = (g, h) => g.every((v, i) => v === h[i]);
  const identity = (n) => range(n);
  const isIdentity = (p) => p.every((v, i) => v === i);

  function cycles(p) {
    const seen = new Set(), out = [];
    for (const i of range(p.length)) {
      if (seen.has(i) || p[i] === i) continue;
      const cyc = [];
      for (let j = i; !seen.has(j); j = p[j]) { seen.add(j); cyc.push(j); }
      out.push(cyc);
    }
    return out;
  }
  const cycleText = (p) => cycles(p).map((c) => "(" + c.map((i) => "x" + SUB[i]).join(" ") + ")").join("") || "identity";
  const orderOf = (p) => { let q = p, n = 1; while (!isIdentity(q)) { q = compose(p, q); n++; } return n; };
  const isEven = (p) => cycles(p).reduce((s, c) => s + c.length - 1, 0) % 2 === 0;

  function randomPerm(n, evenOnly) {
    for (;;) {
      const p = range(n);
      for (let i = n - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [p[i], p[j]] = [p[j], p[i]]; }
      if (!isIdentity(p) && (!evenOnly || isEven(p))) return p;
    }
  }

  // ---- animated stage: token i (the root x_i) sits at the home vertex of perm[i]
  //      home[label] = vertex index; bonds = [{a, b, cls}] drawn between tokens
  function stage(n, home, bonds, spots) {
    const R = 92, C = 125;
    const vertex = spots || range(n).map((k) => {
      const t = (-90 + (360 / n) * k) * Math.PI / 180;
      return [C + R * Math.cos(t), C + R * Math.sin(t)];
    });
    const root = svg("svg", { class: "pentagon", viewBox: "0 0 250 250", role: "img",
      "aria-label": `${n} labelled roots ${spots ? "in a grid" : "on a circle"}; the buttons permute them.` });
    if (!spots) root.append(svg("circle", { class: "orbit", cx: C, cy: C, r: R }));
    const lines = bonds.map((b) => root.appendChild(svg("line", { class: "bond " + (b.cls || "") })));
    const tokens = range(n).map((i) => {
      const g = svg("g", { class: "token" });
      g.append(svg("circle", { r: 15 }), svg("text", { "text-anchor": "middle", dy: "4.5" }, "x" + SUB[i]));
      root.append(g);
      return g;
    });
    const spot = (p) => p.map((image) => vertex[home[image]]);
    let perm = identity(n), pos = spot(perm).map((v) => v.slice()), frame = 0;

    function draw() {
      tokens.forEach((t, i) => t.setAttribute("transform", `translate(${pos[i][0]} ${pos[i][1]})`));
      lines.forEach((line, k) => {
        const p = pos[bonds[k].a], q = pos[bonds[k].b];
        line.setAttribute("x1", p[0]); line.setAttribute("y1", p[1]); line.setAttribute("x2", q[0]); line.setAttribute("y2", q[1]);
      });
    }
    function moveTo(next) {
      cancelAnimationFrame(frame);
      const from = pos.map((p) => p.slice()), to = spot(next);
      perm = next;
      if (window.matchMedia("(prefers-reduced-motion: reduce)").matches) { pos = to.map((p) => p.slice()); draw(); return; }
      const start = performance.now(), T = 520;
      const step = (now) => {
        const u = Math.min(1, (now - start) / T), e = u < 0.5 ? 2 * u * u : 1 - Math.pow(-2 * u + 2, 2) / 2;
        pos = from.map((p, i) => [p[0] + (to[i][0] - p[0]) * e, p[1] + (to[i][1] - p[1]) * e]);
        draw();
        if (u < 1) frame = requestAnimationFrame(step);
      };
      frame = requestAnimationFrame(step);
    }
    draw();
    return { root, apply: (g) => moveTo(compose(g, perm)), set: (p) => moveTo(p.slice()), current: () => perm };
  }

  // ---- shared card assembly
  function card(d, { n, home, bonds, gens, elements, random, lead, facts, extra, spots }) {
    const view = stage(n, home, bonds, spots);
    const status = el("p", { class: "perm-status", "aria-live": "polite" });
    const refresh = () => {
      const p = view.current();
      status.replaceChildren(el("strong", { text: cycleText(p) }),
        isIdentity(p) ? "" : `  ·  order ${orderOf(p)}  ·  ${isEven(p) ? "even" : "odd"}`);
    };
    const act = (fn) => () => { fn(); refresh(); };

    const controls = el("div", { class: "perm-controls" });
    for (const g of gens) {
      controls.append(el("button", { class: "ghost wide", type: "button", onclick: act(() => view.apply(g.perm)) },
        el("strong", { text: g.name }), ` ${g.text ? g.text + " " : ""}${cycleText(g.perm)}`));
    }
    if (random) controls.append(el("button", { class: "ghost wide", type: "button", text: "Random element", onclick: act(() => view.set(random())) }));
    controls.append(el("button", { class: "ghost wide", type: "button", text: "Reset", onclick: act(() => view.set(identity(n))) }));

    const right = el("div", { class: "sym-info" }, lead);
    if (elements) {
      right.append(el("h3", { text: `All ${elements.length} elements` }));
      const chips = el("div", { class: "chips perm-chips" });
      for (const p of elements) chips.append(el("button", { class: "chip", type: "button", text: cycleText(p), onclick: act(() => view.set(p)) }));
      right.append(chips);
    }
    const list = el("dl", { class: "facts" });
    for (const [k, v] of facts) list.append(el("dt", { text: k }), el("dd", {}, v));

    refresh();
    return el("section", { class: "card" }, el("h3", { text: "The Galois group in action" }),
      el("div", { class: "sym-top" }, el("div", { class: "sym-stage" }, view.root, status, controls), right),
      el("div", { class: "sym-bottom" }, el("div", {}, el("h3", { text: "Structure" }), list), extra || el("div")));
  }

  // ------------------------------------------------------------ quintics
  const mod5 = (v) => ((v % 5) + 5) % 5;
  const affine = (a, b) => range(5).map((i) => mod5(a * i + b));     // i -> a i + b
  const SIGMA = { name: "σ", perm: affine(1, 1), text: "rotate" };
  const TAU = { name: "τ", perm: affine(4, 0), text: "reflect" };
  const MU = { name: "μ", perm: affine(2, 0), text: "i ↦ 2i" };
  const QUINTIC = {
    C5: { summary: "5 permutations: the rotations", gens: [SIGMA],
      elements: range(5).map((b) => affine(1, b)), series: "C_5 \\triangleright 1", factors: "C_5",
      tower: "The splitting field $K$ has degree 5 over $\\mathbb{Q}$ and no intermediate fields. Over $\\mathbb{Q}(\\zeta)$ it is generated by a single fifth root, one of the $\\rho_j$ in the formula." },
    D5: { summary: "10 permutations: rotations and reflections", gens: [SIGMA, TAU],
      elements: [1, 4].flatMap((a) => range(5).map((b) => affine(a, b))), series: "D_5 \\triangleright C_5 \\triangleright 1", factors: "C_2,\\ C_5",
      tower: "$\\mathbb{Q} \\subset K^{C_5} \\subset K$ with degrees 2 and 5. The fixed field $K^{C_5}$ of the rotations is a quadratic field, which is where the square root inside the radicands lives; $K$ is then generated by a fifth root $\\rho_j$ once $\\zeta$ is adjoined." },
    F20: { summary: "20 permutations: the maps i ↦ ai + b (mod 5)", gens: [SIGMA, MU],
      elements: [1, 2, 3, 4].flatMap((a) => range(5).map((b) => affine(a, b))), series: "F_{20} \\triangleright D_5 \\triangleright C_5 \\triangleright 1", factors: "C_2,\\ C_2,\\ C_5",
      tower: "$\\mathbb{Q} \\subset \\mathbb{Q}(\\sqrt{D}) \\subset K^{C_5} \\subset K$ with degrees 2, 2 and 5. $\\mathbb{Q}(\\sqrt{D})$ is the fixed field of $D_5$, and $K^{C_5}$ is a cyclic quartic field: a square root of a square root, the nested root in the radicands. $K$ is then generated by a fifth root $\\rho_j$ once $\\zeta$ is adjoined." },
    A5: { summary: "60 permutations: all the even ones", gens: [SIGMA, { name: "κ", perm: [1, 2, 0, 3, 4], text: "3-cycle" }],
      evenOnly: true, series: "A_5 \\triangleright 1", factors: "A_5\\ \\text{(simple, not abelian)}",
      tower: "$A_5$ has no normal subgroups other than itself and the trivial group, so the splitting field (degree 60) cannot be reached by a tower of radical extensions." },
    S5: { summary: "all 120 permutations", gens: [SIGMA, { name: "t", perm: [1, 0, 2, 3, 4], text: "swap" }],
      series: "S_5 \\triangleright A_5 \\triangleright 1", factors: "C_2,\\ A_5\\ \\text{(simple, not abelian)}",
      tower: "The first step $\\mathbb{Q} \\subset \\mathbb{Q}(\\sqrt{D})$ is a square root, but the remaining extension of degree 60 has the simple group $A_5$, so the tower of radicals cannot continue." },
  };

  function lattice(current) {
    const nodes = {
      S5: [150, 30, "S₅", 120, false], A5: [78, 92, "A₅", 60, false], F20: [222, 92, "F₂₀", 20, true],
      D5: [150, 154, "D₅", 10, true], C5: [150, 216, "C₅", 5, true],
    };
    const root = svg("svg", { class: "lattice", viewBox: "0 0 300 252", role: "img",
      "aria-label": "Subgroup diagram: C5 inside D5, D5 inside F20 and A5, both inside S5. C5, D5 and F20 are solvable; A5 and S5 are not." });
    for (const [a, b] of [["S5", "A5"], ["S5", "F20"], ["A5", "D5"], ["F20", "D5"], ["D5", "C5"]]) {
      root.append(svg("line", { class: "edge", x1: nodes[a][0], y1: nodes[a][1] + 19, x2: nodes[b][0], y2: nodes[b][1] - 19 }));
    }
    for (const [name, [x, y, label, order, solvable]] of Object.entries(nodes)) {
      const g = svg("g", { class: `node ${solvable ? "solvable" : "unsolvable"}${name === current ? " current" : ""}` });
      g.append(svg("rect", { x: x - 46, y: y - 19, width: 92, height: 38, rx: 10 }));
      g.append(svg("text", { class: "label", x, y: y - 1, "text-anchor": "middle" }, label));
      g.append(svg("text", { class: "sub", x, y: y + 12, "text-anchor": "middle" }, `order ${order}`));
      root.append(g);
    }
    return root;
  }

  function quinticCard(d) {
    const info = QUINTIC[d.group.name];
    const lead = el("p", { class: "prose" });
    lead.append("The Galois group ", math(d.group.latex), ` consists of ${info.summary}. `,
      d.solvable
        ? "The labels are the roots as numbered in the formulas above, so each button is an actual symmetry of this equation."
        : "Every permutation shown is realised by a symmetry of this equation.",
      " The picture shows how the labels are permuted, not where the roots lie in the plane.");
    const legend = el("p", { class: "legend" },
      el("span", { class: "swatch solvable" }), "solvable", el("span", { class: "swatch unsolvable" }), "not solvable",
      el("span", { class: "swatch current" }), "this polynomial");
    return card(d, {
      n: 5, home: range(5), bonds: range(5).map((i) => ({ a: i, b: (i + 1) % 5 })),
      gens: info.gens, elements: info.elements, lead,
      random: info.elements ? null : () => randomPerm(5, info.evenOnly),
      facts: [
        ["Generators", info.gens.map((g) => `${g.name} = ${cycleText(g.perm)}`).join(",  ")],
        ["Composition series", math(info.series)],
        ["Composition factors", math(info.factors)],
        [d.solvable ? "Field tower" : "Why no tower", rich(info.tower, "span")],
      ],
      extra: el("div", {}, el("h3", { text: "The five possible groups" }), lattice(d.group.name), legend),
    });
  }

  // ------------------------------------------------------------ degrees 2, 3, 4 and 6
  /** Vertex for each root so that blocks are easy to see: blocks of three become
   *  the two triangles of a hexagram and paired roots sit opposite each other. */
  function layout(n, blocks, cycles) {
    const home = Array(n).fill(-1), used = new Set(), half = n / 2;
    const put = (label, vertex) => { if (home[label] < 0 && !used.has(vertex)) { home[label] = vertex; used.add(vertex); } };
    const T = blocks.triples[0], P = blocks.pairs[0], Q = (blocks.quads || [])[0], F = (blocks.halves || [])[0];
    const partner = (label) => { const pr = P && P.find((p) => p.includes(label)); return pr ? (pr[0] === label ? pr[1] : pr[0]) : -1; };
    if (F) {
      // two pentagons: one on the even vertices, one on the odd, each in the cyclic order the
      // group rotates it when that is known; paired roots sit opposite each other
      const first = (cycles && cycles[0]) || F[0], second = (cycles && cycles[1]) || F[1];
      first.forEach((label, k) => put(label, 2 * k));
      first.forEach((label, k) => { const other = partner(label); if (other >= 0) put(other, (2 * k + 5) % 10); });
      second.forEach((label, k) => put(label, 2 * k + 1));
    } else if (T && n === 9) {
      // three triangles of an enneagram: block k sits on the vertices k, k + 3, k + 6
      T.forEach((block, k) => block.forEach((label, j) => put(label, 3 * j + k)));
    } else if (T) {
      T[0].forEach((label, k) => put(label, 2 * k));
      T[0].forEach((label, k) => { const other = partner(label); if (other >= 0 && T[1].includes(other)) put(other, (2 * k + 3) % 6); });
    } else if (Q) {
      // two squares: one on the even vertices, one on the odd; paired roots opposite each other inside a square
      Q.forEach((block, side) => {
        const order = [];
        for (const label of block) {
          if (order.includes(label)) continue;
          const other = partner(label);
          order.push(label);
          if (other >= 0 && block.includes(other)) order.push(other);
        }
        const slots = order.length === 4 && P && block.includes(partner(order[0])) ? [0, 2, 1, 3] : [0, 1, 2, 3];
        order.forEach((label, k) => put(label, 2 * slots[k] + side));
      });
    } else if (P) {
      P.forEach((pr, k) => { put(pr[0], k); put(pr[1], k + half); });
    }
    for (const label of range(n)) {
      if (home[label] < 0) put(label, range(n).find((v) => !used.has(v)));
    }
    return home;
  }

  /** Composition factors as LaTeX; a long list is shortened by counting repeats. */
  function factorTex(factors) {
    if (factors.length <= 4) return factors.join(",\\ ");
    const runs = [];
    for (const f of factors) {
      const last = runs[runs.length - 1];
      if (last && last[0] === f) last[1]++;
      else runs.push([f, 1]);
    }
    return runs.map(([f, n]) => (n > 1 ? `${n} \\times ${f}` : f)).join(",\\ ");
  }

  function actionCard(d) {
    const a = d.action, n = d.degree, T = a.blocks.triples[0], P = a.blocks.pairs[0], Q = (a.blocks.quads || [])[0];
    const F = (a.blocks.halves || [])[0];                              // two blocks of five (degree 10)
    const plane = a.plane || null;                                     // nine roots as the points of the plane F3 x F3
    const home = plane ? range(n) : a.home || layout(n, a.blocks, a.cycles);
    const spots = plane ? plane.map(([u, v]) => [125 + (u - 1) * 74, 125 + (v - 1) * 74]) : null;
    const bonds = [];
    if (plane) {                                                       // one parallel class: the three rows of the grid
      for (const v of [0, 1, 2]) {
        const row = range(n).filter((i) => plane[i][1] === v);
        for (const [i, j] of [[0, 1], [1, 2], [0, 2]]) bonds.push({ a: row[i], b: row[j], cls: "tri" });
      }
    }
    if (Q || F) {
      for (const block of Q || F) {                                          // the outline of each block, in the order it is drawn
        const ring = block.slice().sort((u, v) => home[u] - home[v]);
        ring.forEach((label, k) => bonds.push({ a: label, b: ring[(k + 1) % ring.length], cls: "tri" }));
      }
    }
    if (T) for (const block of T) for (const [i, j] of [[0, 1], [1, 2], [0, 2]]) bonds.push({ a: block[i], b: block[j], cls: "tri" });
    if (P) for (const pr of P) bonds.push({ a: pr[0], b: pr[1], cls: "pair" });
    for (const [i, j] of a.edges || []) bonds.push({ a: i, b: j });
    // Every pair of points of a Fano plane lies on a line, so the seven lines together form the
    // complete graph; one line is drawn bold so that it can be followed (bold last = on top).
    const fano = a.lines || [];
    fano.slice(1).concat(fano.slice(0, 1)).forEach((line, k, all) => {
      for (const [i, j] of [[0, 1], [1, 2], [0, 2]]) bonds.push({ a: line[i], b: line[j], cls: k === all.length - 1 ? "tri strong" : "tri faint" });
    });
    const hasLines = (a.lines || []).length > 0;
    const gens = a.generators.map((perm, i) => ({ name: "g" + SUB[i + 1], perm, text: "" }));
    const pool = a.elements ? a.elements.filter((p) => !isIdentity(p)) : null;
    const random = pool
      ? (pool.length > 1 ? () => pool[Math.floor(Math.random() * pool.length)] : null)
      : () => {                                                       // a random word in the generators
        let p = identity(n);
        for (let i = 0; i < 40 || isIdentity(p); i++) p = compose(a.generators[Math.floor(Math.random() * a.generators.length)], p);
        return p;
      };
    const count = { 2: "two", 3: "three", 4: "four", 6: "six", 7: "seven", 8: "eight", 9: "nine", 10: "ten" }[n];

    const lead = el("p", { class: "prose" });
    lead.append("The Galois group ", math(d.group.latex), ` has ${a.order} elements. `,
      "The labels are the roots as numbered in the list above, and the permutations shown are the ones that belong to the group for this equation. ");
    if (a.note) {
      lead.append(window.QS.rich(a.note + " ", "span"));
    } else if (T || P || Q || F) {
      const kinds = [T ? `the ${n === 9 ? "three" : "two"} triangles are the blocks of three` : "", Q ? "the two squares are the blocks of four" : "",
        F ? "the two pentagons are the blocks of five" : "", P ? "the dashed links join the blocks of two" : ""].filter(Boolean);
      lead.append("Every one of them maps blocks to blocks: ", kinds.join(" and "), ". ");
    } else if (n >= 4) {
      lead.append("No partition of the roots into blocks is preserved, so the group is primitive. ");
    } else if (a.order === (n === 3 ? 6 : 2)) {
      lead.append(`Every permutation of the ${count} roots occurs. `);
    } else {
      lead.append("Only the rotations occur: no symmetry swaps two roots and fixes the third. ");
    }
    lead.append("The picture shows how the labels are permuted, not where the roots lie in the plane.");

    const legend = el("p", { class: "legend" });
    if (T) legend.append(el("span", { class: "key tri" }), "blocks of three");
    if (Q) legend.append(el("span", { class: "key tri" }), "blocks of four");
    if (F) legend.append(el("span", { class: "key tri" }), "blocks of five");
    if (P) legend.append(el("span", { class: "key pair" }), "blocks of two");
    const blockText = (parts) => parts.map((part) => part.map((b) => "{" + b.map((i) => "x" + SUB[i]).join(", ") + "}").join(" ")).join("  or  ");
    const facts = [
      ["Order", String(a.order)],
      ["Generators", gens.map((g) => `${g.name} = ${cycleText(g.perm)}`).join(",  ")],
      ["Composition factors", math(factorTex(a.factors))],
      ["Solvable", a.solvable ? "yes: every composition factor is cyclic" : "no: one composition factor is a non-abelian simple group"],
    ];
    if (a.blocks.triples.length) facts.push(["Blocks of three", blockText(a.blocks.triples)]);
    if ((a.blocks.quads || []).length) facts.push(["Blocks of four", blockText(a.blocks.quads)]);
    if ((a.blocks.halves || []).length) facts.push(["Blocks of five", blockText(a.blocks.halves)]);
    if (a.blocks.pairs.length) facts.push(["Blocks of two", blockText(a.blocks.pairs)]);
    if (hasLines) facts.push(["Lines of the Fano plane", a.lines.map((line) => "{" + line.map((i) => "x" + SUB[i]).join(", ") + "}").join(" ")]);
    const reduces = n === 10 ? (P ? "the equation reduces to a quintic followed by quadratics" : "the equation reduces to two quintics over a quadratic field")
      : n === 9 ? "the equation reduces to cubics over a cubic field"
      : n === 8 ? "the equation reduces to quartics and quadratics"
      : n === 6 ? "the equation reduces to cubics and quadratics" : "the quartic comes apart into quadratic steps";
    return card(d, {
      n, home, bonds, gens, lead, random, spots,
      elements: a.elements && a.order <= 24 ? a.elements : null,
      facts, extra: plane ? el("div", {}, el("h3", { text: "Reading the picture" }),
        el("p", { class: "legend" }, el("span", { class: "key tri" }), "three parallel lines"),
        el("p", { class: "prose", text: "The grid is a plane with nine points and twelve lines of three points each: the rows, the columns, and the diagonals, which wrap around the edges. The links mark the three rows. Apply a generator and watch them: they always land on three parallel lines again, possibly columns or wrapped diagonals. No symmetry tears a line apart, and that rigid geometry is why the roots can be written with cube roots." }))
        : hasLines ? el("div", {}, el("h3", { text: "Reading the picture" }),
        el("p", { class: "legend" }, el("span", { class: "key strong" }), "one line, to follow", el("span", { class: "key tri" }), "the other six"),
        el("p", { class: "prose", text: "A line of the plane is a set of three roots; any two lines meet in exactly one root and each root lies on three lines. The roots are placed so that the seven lines are the seven triangles of one shape: step 1, then 2, then 4 around the heptagon. Apply a generator and watch the bold triangle: it always lands on a triangle of that same shape, never on its mirror image. No symmetry tears a line apart." }))
        : T || P || Q || F ? el("div", {}, el("h3", { text: "Reading the picture" }), legend,
        el("p", { class: "prose", text: `Apply a generator and watch the ${F && P ? "pentagons and links" : F ? "pentagons" : T && P ? "triangles and links" : T ? "triangles" : Q && P ? "squares and links" : Q ? "squares" : "links"} move as rigid pieces: that is what it means for the group to preserve a block system, and it is why ${reduces}.` })) : null,
    });
  }

  window.QS.symmetryCard = (d) => {
    if (d.degree === 5 && d.group && QUINTIC[d.group.name]) return quinticCard(d);
    if (d.action) return actionCard(d);
    return null;
  };
})();
