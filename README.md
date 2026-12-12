# Polynomial solvability and radical solver

`lowdegree.py`, `quintic.py`, `sextic.py`, `septic.py`, `octic.py`, `nonic.py`
and `decic.py` take a polynomial of degree up to ten with rational coefficients
and

1. decide whether it is solvable by radicals (and name the Galois group when it
   is irreducible), and
2. if it is solvable, produce radical expressions for all the roots, simplify
   them, and check them numerically.

`general.py` extends the first question to degrees 11 to 60. There the answer
is one of three: solvable, not solvable, or **not decided**. The first two are
proofs; the third is reported whenever none of the general arguments applies
(see [Degrees 11 to 60](#degrees-11-to-60)).

## Web application

A single-page interface (`app.py` + `static/`) wraps the solvers. You type the
equation into one box the way you would write it (`x^5 - 5x + 12`,
`2x^3 = 3/4 x - 1`, `(x^2 + 1)(x^3 - 2)`, or a bare coefficient list). The page
parses it exactly (`static/parser.js`: BigInt fractions, implicit
multiplication, powers, parentheses, an optional right-hand side), shows what
it understood and the degree it detected, and offers checkboxes for the
sections that make sense for that degree. Results are shareable by URL
(`/?c=1,0,0,0,15,12`). The interface uses an Aero-style theme: sky and aurora
background, frosted-glass panels, gel buttons, with a dark variant that follows
the system setting.

| degree | what you get |
| --- | --- |
| 1 | the rational root |
| 2 to 4 | the exact roots by the quadratic formula, Cardano's formula or Ferrari's method, the Galois group (C₂; C₃ or S₃; C₄, V₄, D₄, A₄ or S₄), a proof, and the interactive group view |
| 5 | solvability, Galois group, radical roots when they exist, proof, interactive group view, special functions |
| 6 | solvability, Galois group, radical roots when they exist, proof, interactive group view |
| 7 | solvability, Galois group, radical roots when they exist, proof, interactive group view |
| 8 | solvability, Galois group (one of 50), radical roots when they exist, proof, interactive group view |
| 9 | solvability, Galois group (one of 34), radical roots when they exist, proof, interactive group view |
| 10 | solvability, Galois group (one of 45), radical roots when they exist, proof, interactive group view |
| 11 to 60 | a proven verdict when a general argument decides it, otherwise "not decided"; the Galois group when the argument identifies it; a proof or an account of what was tried; how the roots are written for the shapes that are solvable by construction |

Every degree also gets a plot of the roots, and, up to degree 20, RootOf forms
with certified isolating boxes and decimals to any precision.

Beyond the solver itself the page offers:

- **A proof for each verdict**, specific to the polynomial entered. The most
  elementary argument that applies is chosen and every step is checked first:
  Eisenstein's criterion (also after a shift x → x + c) or irreducibility
  modulo a prime; Sturm's theorem and complex conjugation for the classical
  "5-cycle plus transposition" proof of S₅; Dedekind's theorem (factor degrees
  modulo a prime not dividing the discriminant) when that does not apply; the
  square discriminant and a 3-cycle for A₅; the resolvent root, discriminant
  and the invariant δ for C₅, D₅ and F₂₀. See `proof.py`.
- **The Galois group in action**: an animated polygon on which the group's
  generators and elements permute the root labels, with cycle notation and
  composition factors. For quintics it is a pentagon, with the field tower
  behind the radical formula and a diagram of the five possible groups. For
  sextics it is a hexagon on which the block systems are drawn (two triangles
  for blocks of three, dashed links for blocks of two), so you can watch every
  symmetry move the blocks as rigid pieces. Degrees 2 to 4 get the same view
  on two, three or four points, with the preserved pairing drawn for the
  quartic groups C₄, D₄ and V₄. Octics get an octagon with the blocks of four
  drawn as two squares and the blocks of two as dashed links. Nonics get an
  enneagon with the three blocks of three as triangles, or, for the primitive
  solvable groups, a 3 by 3 grid: the plane with nine points on which the group
  acts by affine maps, with three parallel lines marked. Decics get a decagon
  with the two blocks of five drawn as pentagons (each in the cyclic order the
  group rotates it) and the blocks of two as dashed links. In every case the
  permutations are the ones that belong to the group for the roots as listed on
  the page.
- **Exact forms for every quintic**, solvable or not (`formats.py`): each root
  as RootOf(f, k) with a certified isolating interval or rectangle with
  rational corners, decimals to up to 2000 digits, and for quintics of the
  form x⁵ + px + q a hypergeometric ₄F₃ expression and, when p > 0, a Bring
  radical. Special-function values are checked against the polynomial before
  they are shown.
- **Generate**: families of solvable polynomials with sliders, for degrees 5
  to 10. Quintics: De Moivre, pure, the Spearman–Williams trinomials,
  Lehmer's cyclic quintics, Brumer's dihedral family. Sextics: cubics in x²,
  quadratics in x³, pure, products of two conjugate cubics
  (x³ + ax + b)² − d(cx + e)², the palindromic type
  (x² + r)³ + px²(x² + r) + qx³, and Gras's cyclic sextics. Septics: De Moivre
  (x⁷ − 7ax⁵ + 14a²x³ − 7a³x − b), pure, an order-21 family, cyclic septics from
  Gaussian periods, and a table of dihedral septics (see below). Octics:
  quartics in x², quadratics in x⁴, pure, two conjugate quartics, the
  palindromic type, cyclic octics from Gaussian periods, and two families with
  the primitive solvable groups of order 56 and 168 (see below). Nonics: cubics
  in x³, pure, a cubic of a cubic, De Moivre, cyclic nonics from Gaussian
  periods, sums of roots of two cyclic cubics, three-division on an elliptic
  curve (AGL₂(𝔽₃)), and two tabulated families with the primitive groups of
  order 36 and 72 (see below). Decics: quadratics in x⁵, pure, De Moivre's
  quintic in x², the De Moivre decic, cyclic decics from Gaussian periods, a
  cyclic quintic in x², cyclic, dihedral and De Moivre quintics over a
  quadratic field, a dihedral quintic plus a square root, and sums of two roots
  of a quintic (see below). Every member
  is re-verified by the solver as you move.
- **Search**: databases of classified quintics, sextics, septics, octics,
  nonics and decics with filters for Galois group, number of real roots,
  coefficient size, and complexity of the radical form (quintics), block
  structure (sextics, octics, nonics and decics) or whether the radical form needs a cubic (septics), plus tables of
  how often each group occurs.

### The database

`build_database.py` classified all 4,084,101 monic quintics with integer
coefficients in [−10, 10] (about two minutes on 22 cores):

| class | count |
| --- | ---: |
| reducible | 468,827 |
| S₅ | 3,612,738 |
| A₅ | 1,142 |
| F₂₀ | 476 |
| D₅ | 898 |
| C₅ | 20 |

`data/quintics.json` holds the counts by height and number of real roots, every
irreducible quintic whose group is not S₅ (2,536 of them), and for S₅ the first
2,000 with five real roots plus a small sample. Rebuild with
`.venv/bin/python build_database.py 10`. Most polynomials are settled by
factor patterns modulo primes and the discriminant; the rest go through the
full solver. A random sample of 1,020 stored entries was compared with
`sympy.galois_group` with no disagreement, and the counts for coefficients in
[−2, 2] match a brute-force SymPy classification exactly.

The same was done for sextics: `build_database.py 6 --degree 6` classified all
4,826,809 monic sextics with coefficients in [−6, 6] (about five minutes on 22
cores) into `data/sextics.json`:

| class | count |
| --- | ---: |
| reducible | 817,846 |
| S₆ | 3,982,144 |
| A₆ | 684 |
| PGL₂(5) | 294 |
| PSL₂(5) | 462 |
| solvable (12 groups) | 25,379 |

All 16 transitive groups of degree 6 occur. The solvable ones are dominated by
S₃ ≀ S₂ (15,024) and S₄ × C₂ (7,833); the rarest are C₆ (20), A₄ (30), S₃ (34)
and 3²:4 (36). Every irreducible sextic whose group is not S₆ is stored
(26,819), plus the 50 S₆ sextics with six real roots and 150 examples for each
other real-root count. Irreducibility comes from factor degrees modulo primes;
a (5,1) pattern proves the group unsolvable, and a cycle type that PGL₂(5) or
PSL₂(5) lacks then pins it to S₆ or A₆. Everything else, including every
solvable candidate, goes through `sextic.py`. A sample of 1,072 entries matched
`sympy.galois_group`, and the counts for coefficients in [−1, 1] match a
brute-force classification.

### Sextics

Switch the Solve tab to "Sextic · degree 6" (or pass seven coefficients to the
API, or use `sextic.py` on the command line):

```bash
.venv/bin/python sextic.py 1 0 0 0 0 0 -2
```

A solvable transitive group of degree 6 is always imprimitive, and every
imprimitive group of degree 6 lies in S₃ ≀ S₂ (order 72) or S₂ ≀ S₃ (order 48),
both solvable. So an irreducible sextic is solvable by radicals exactly when
its roots split, compatibly with the Galois group, into

- **two blocks of three**: f = g·g′ over a quadratic field Q(√d), with g a cubic
  and g′ its conjugate; the roots come from Cardano's formula over Q(√d); or
- **three blocks of two**: f(x) = ∏ (x² − a(w)x + b(w)) over the three roots w of
  a rational cubic W; solve W by Cardano, then three quadratics.

`sextic.py` tests the 10 + 15 possible partitions with resolvents (integer
coefficients recovered from high-precision roots, Tschirnhaus fallback for
repeated roots), builds the decomposition, and then **verifies it exactly**:
g·g′ is multiplied out in Q(√d), or the resultant of W with the quadratic is
computed, and compared with f. A "solvable" verdict therefore rests on an exact
identity. When both kinds of block system exist the shorter radical form is
used. A "not solvable" verdict is backed by a prime p for which f mod p has
factor degrees (5, 1): that puts a 5-cycle in the Galois group, which no
solvable group of degree 6 contains.

The name of the Galois group (one of the 16 transitive groups 6T1–6T16) comes
from SymPy's `galois_group`, and the solver refuses to answer if that name and
its own block structure disagree. Reducible sextics are solved factor by
factor; a factor of degree 5 goes through `quintic.py`, so a reducible sextic
can be unsolvable.

For the interactive group view, `sextic.py` works out which conjugate of the
named group is the Galois group for the roots in the order shown. For each
conjugate K it sums a monomial with trivial stabiliser over K; that sum is
fixed by exactly K, so it is a rational integer at the roots when the Galois
group lies in K. Several such tests with different monomials and Tschirnhaus
transformations are intersected until one conjugate remains (special
polynomials, such as those whose roots are roots of unity, let wrong
conjugates pass a single test). The result is checked against the block
systems, and in the tests against complex conjugation, which must always
belong to the group.

For sextics the page shows the verdict, group, roots, plot, proof, group view
and exact forms, and the Generate and Search tabs cover sextics too. The
special functions remain quintic-only, and there is no symbolic "Prove
exactly" step (the exact decomposition check plays that role).

### Septics

`septic.py` decides solvability, names the Galois group, and writes the roots
of a solvable septic in radicals.

```bash
.venv/bin/python septic.py 1 0 0 0 0 0 -7 3
```

Seven is prime, so the theory mirrors the quintic. The transitive groups of
degree 7 are C₇, D₇, C₇⋊C₃ (order 21) and F₄₂ = AGL(1,7), which are solvable,
and PSL₃(𝔽₂) (order 168), A₇ and S₇, which are not.

- **Not solvable.** Every non-identity element of AGL(1,7) has cycle type 7,
  6+1, 3+3+1 or 2+2+2+1. A prime p for which f mod p has factor degrees of any
  other shape puts a forbidden permutation in the group (Dedekind), which is an
  exact and cheap certificate. The group is then S₇ if the discriminant is not
  a square; otherwise A₇ if some cycle type does not occur in PSL₃(𝔽₂);
  otherwise a degree-30 resolvent, built from the 30 ways of putting a Fano
  plane on the roots, decides between PSL₃(𝔽₂) and A₇.
- **Solvable.** θ = Σ yᵢ²(yᵢ₊₁yᵢ₋₁ + yᵢ₊₂yᵢ₋₂ + yᵢ₊₃yᵢ₋₃) is fixed by exactly
  AGL(1,7) (checked by brute force over S₇), so it has 120 conjugates. As for
  the quintic, the integer resolvent of degree 120 is recovered from roots
  computed to several hundred digits; a simple integer root proves the group
  lies in F₄₂ and gives a heptagonal numbering of the roots. The six numbers
  Aₐ = Σ yᵢ² yᵢ₊ₐ are then permuted by G/C₇, so the degree of the irreducible
  factors of ∏(X − Aₐ) is |G|/7, which names the group.

- **Radical formula.** With ζ = e^{2πi/7} and the heptagonal numbering, put
  ρⱼ = (Σᵢ yᵢ ζ^{ij}) / (7a₇), so that xₘ = −a₆/(7a₇) + Σⱼ ζ^{−jm} ρⱼ. The Galois
  group permutes ρ₁⁷…ρ₆⁷ by multiplying the index, so the pairs {j, 7−j} are
  blocks: the products wₖ = ρⱼρ₇₋ⱼ and the sums sₖ = ρⱼ⁷ + ρ₇₋ⱼ⁷ (three of each)
  are either rational or the roots of a cyclic cubic. They are recovered
  exactly, the cubic is solved by Cardano's formula, and

      ρⱼ⁷, ρ₇₋ⱼ⁷ = ( sₖ ± √(sₖ² − 4wₖ⁷) ) / 2.

  This is the degree-7 analogue of Cardano's uv = −p/3. Each seventh root is
  given with an explicit branch, and for a septic with one real root the real
  root is a sum of real seventh roots. For x⁷ − 7x⁵ + 14x³ − 7x − 3 the result
  is ⁷√((3+√5)/2) + ⁷√((3−√5)/2); for x⁷ − 2 it is ⁷√2. The seven full
  expressions (with ζ itself written in radicals) are checked numerically
  against the roots.

  The integer model uses the smallest L for which L·x is an algebraic integer
  rather than the leading coefficient, which keeps the working precision in the
  hundreds of digits instead of the thousands for inputs like (5x/7 + 1/2)⁷ − 2.

SymPy's `galois_group` stops at degree 6, so there is no independent library
check here. Instead the tests compare each named group with the statistics of
factor degrees modulo thousands of primes, which by Chebotarev's theorem must
match the cycle-type frequencies in the group; examples of all seven groups
pass, with no impossible cycle type ever appearing. The group view shows a
heptagon for the solvable groups (maps i ↦ ai + b) and the seven lines of the
Fano plane for PSL₃(𝔽₂).

Reducible septics are solved factor by factor with the solvers for degrees 1 to
6, so their roots do come out in radicals whenever every factor is solvable.

#### Septic families

- **De Moivre**: x⁷ − 7ax⁵ + 14a²x³ − 7a³x − b has the roots u + a/u, where u⁷
  runs over the roots of t² − bt + a⁷. The group is F₄₂ in general.
- **Order 21**: the De Moivre septic with a = s² + sn + 2n² and b = a³(2s + n).
  Then b² − 4a⁷ = −7(a³n)², so the only square root needed is √−7, which lies
  in ℚ(ζ₇) already; the group drops to C₇⋊C₃ and all seven roots are real.
  (Reducible when 2s + n = 0.)
- **Cyclic**: the polynomial of the seven Gaussian periods of conductor n, for
  n = 49 and primes n ≡ 1 (mod 7) up to 491. The browser computes it in
  floating point and rounds; `build_database.period_polynomial` does the same
  with 60 digits, and the tests compare the two lists of conductors.
- **Dihedral**: D₇ has no comparably simple family, so this is a table taken
  from the database: among all septics with coefficients in [−5, 5] the D₇ ones
  belong to exactly four quadratic fields, ℚ(√−71), ℚ(√−151), ℚ(√−223) and
  ℚ(√−251), which are the first four imaginary quadratic fields of class number
  7. The table holds the smallest septic for each.

#### Septic database

`build_database.py 5 --degree 7` classified all 19,487,171 monic septics with
coefficients in [−5, 5] (about eleven minutes on 22 cores) into
`data/septics.json`:

| class | count |
| --- | ---: |
| reducible | 3,640,635 |
| S₇ | 15,845,474 |
| A₇ | 428 |
| PSL₃(𝔽₂) | 558 |
| F₄₂ | 12 |
| C₇⋊C₃ | 0 |
| D₇ | 64 |
| C₇ | 0 |

Only 76 of the 15.8 million irreducible septics in that range are solvable
(1 in 208,507), none is cyclic or of order 21, and no S₇ septic there has seven
real roots. So that every group can be searched, the file also holds 290
members of the generator families with larger coefficients, marked `"x": 1`
with the family name in `"f"`; the search includes them unless `extras=0`, and
they are not part of the counts. `build_database.py --degree 7 --extras-only`
recomputes just those.

An odd factor pattern modulo a prime together with one that F₄₂ does not
contain proves S₇, which settles almost every septic after a few primes; a
square discriminant with a pattern outside PSL₃(𝔽₂) proves A₇; everything else
goes through `septic.py`. SymPy cannot name Galois groups of degree 7, so the
tests check a sample of every group against factor-degree statistics over the
primes below 4000 instead, and re-classify every septic with coefficients in
{−1, 0, 1} without the builder's shortcuts.

### Octics

`octic.py` decides solvability, names the Galois group among the 50 transitive
groups of degree 8, and writes the roots of a solvable octic in radicals.

```bash
.venv/bin/python octic.py 1 0 0 0 0 0 0 0 -2
```

**Which octics are solvable.** Forty-five of the 50 groups are solvable. Every
imprimitive group is: it preserves four blocks of two roots (and lies in
C₂≀S₄, order 384) or two blocks of four (and lies in S₄≀C₂, order 1152), and
both wreath products are solvable. Of the seven primitive groups only
C₂³⋊C₇ = AGL(1,8) (order 56) and C₂³⋊(C₇⋊C₃) = AΓL(1,8) (order 168) are
solvable; PSL₂(𝔽₇), PGL₂(𝔽₇), AGL₃(𝔽₂), A₈ and S₈ are not.

**The group table.** `octic_groups.py` holds generators for the 50 groups,
taken from the GAP transitive groups library [8], so the keys `8T1` … `8T50`
are the standard numbers. Everything else is computed from the generators:
orders (checked against the published ones), cycle types, block systems, and,
by `build_octic_groups.py`, the subgroup lattice. For each group K that script
finds one representative M of every K-conjugacy class of maximal transitive
subgroups (brute force over S₈, about two seconds), together with a monomial
x^e whose M-orbit sum F has stabiliser exactly M inside K. The result is
`data/octic_groups.json`. The invariants found are small: F = Σ xᵢxⱼ over the
pairs inside blocks separates S₄≀C₂ and C₂≀S₄ from S₈, and a sum of 28
products of four roots separates PGL₂(𝔽₇).

```bash
.venv/bin/python build_octic_groups.py
```

**Finding the group** (Stauduhar's method [7], with the relative resolvents of
[9]). Suppose the group G is known to lie in K for the roots in some order.
The [K:M] images of F under K are permuted by G and are algebraic integers, so
an image fixed by G is an integer.

- If no image is an integer, G lies in no conjugate of M.
- If one image equals an integer n and no other image does, G lies in the
  conjugate of M fixing it, and the roots are reordered so that this conjugate
  is M itself. That the image equals n exactly is certified through the
  integer ∏(n − Fⱼ) over all images: it is computed to be below 1 in absolute
  value, so it is 0. Only the one image has to be computed to high precision
  (the roots are refined by Newton's method as far as needed).
- Repeated values are separated by a Tschirnhaus transformation. Pure equations
  x⁸ = c make every invariant of degree not divisible by 8 vanish, so the list
  of transformations reaches degree 7.

Two exact shortcuts do most of the work. Factor degrees modulo a prime are the
cycle type of an element of G (Dedekind), which rules out every M that has no
such element; and G lies in A₈ exactly when the discriminant is a square. For a
typical octic these alone rule out A₈, S₄≀C₂, C₂≀S₄ and PGL₂(𝔽₇), which proves
S₈ without any numerics. When no maximal subgroup of K survives, G = K, and
because the roots were reordered along the way, the result is the group as
actual permutations of the listed roots, which the group view shows.

**Radical formulas.**

- *Four blocks of two.* f(x) = ∏ (x² − a(w)x + b(w)) over the four roots w of a
  quartic W with rational coefficients. W, a and b are recovered exactly and the
  identity is verified as a resultant; W is solved by Ferrari's method and the
  quadratic formula does the rest. For an even octic this is just x = ±√w.
- *Two blocks of four* (used when there are no blocks of two). f = g·g′ over a
  quadratic field ℚ(√d) with g a quartic; the factorisation is verified in exact
  arithmetic in ℚ(√d), and each quartic is solved by Ferrari's method with
  coefficients in ℚ(√d): a cube root C± gives a root m± of the resolvent cubic,
  S± = √(2m±), and x = shift + (εS± ± √(−2p − 2m± − 2εq/S±))/2.
- *The two primitive groups.* The normal subgroup V = C₂³ acts on the roots as
  the translations of 𝔽₂³. For each of the seven non-zero linear forms c the
  signed sum θ_c = Σᵥ (−1)^{c(v)} y_v satisfies θ_c² ∈ the fixed field of V, and
  the seven squares are the roots of a septic with group C₇ or C₇⋊C₃, which
  `septic.py` solves with seventh roots. Then x_v = (Σy + Σ_c (−1)^{c(v)} θ_c)/8:
  every root is a rational number plus a signed sum of seven square roots.

Every formula is checked numerically against the roots (to 45+ digits for the
first two kinds; to 30 for the third, where the septic's roots are carried at
30 digits).

**Checks.** SymPy cannot name Galois groups of degree 8, so the tests validate
the classifier in three independent ways: against published examples (classical
ones such as x⁸ − 2, the cyclotomic fields and Dedekind's quaternion field, and
number fields whose group label was read from the LMFDB for 8T1–8T5 and 8T25);
against factor-degree statistics over the primes between 400 and 6000, which
the classifier does not use; and against the degrees of the irreducible factors
of the resolvents of sums of two, three and four roots, which must be the orbit
lengths of the group on 2-, 3- and 4-sets. The last two reject neighbouring
groups in the lattice, which the tests also confirm.

Reducible octics are solved factor by factor with the solvers for degrees 1 to 7.

#### Octic families

- **Quartic in x²**, **quadratic in x⁴**, **pure**, **two conjugate quartics**
  ((x⁴ + ax + b)² − d(x² + cx + e)²) and the **palindromic type**
  ((x² + 1)⁴ + px²(x² + 1)² + qx³(x² + 1) + rx⁴, a quartic in w = x + 1/x): the
  imprimitive constructions. The first and last give C₂≀S₄ in general, the
  conjugate quartics S₄≀C₂.
- **Cyclic**: the polynomial of the eight Gaussian periods of a prime conductor
  n ≡ 1 (mod 8), for n up to 257. The periods are real only when n ≡ 1 (mod
  16), so the browser computes with complex numbers before rounding.
- **Primitive, order 56 and order 168.** Start from a septic field whose roots
  r₀…r₆ the group permutes by i ↦ ai + b (Gaussian periods for C₇, a De Moivre
  septic for C₇⋊C₃). Put gᵢ = t − rᵢ and sᵢ² = gᵢgᵢ₊₁gᵢ₊₂gᵢ₊₄. Because
  (1 + x + x² + x⁴)(1 + x + x³) = 1 + x⁷ + 2(x + … + x⁵), the product
  sᵢ²sᵢ₊₁²sᵢ₊₃² is the square of g₀⋯g₆/gᵢ₊₆, so the signs can be chosen with
  sᵢsᵢ₊₁sᵢ₊₃ = g₀⋯g₆/gᵢ₊₆; exactly eight sign patterns do, and the eight sums
  s₀ + … + s₆ are the roots of an octic with group C₂³⋊C₇ or C₂³⋊(C₇⋊C₃). The
  coefficients outgrow double precision, so the page uses a table computed to
  150 digits by `build_database.affine_table`; the tests recompute it.

#### Octic database

`build_database.py` classified all 43,046,721 monic octics with coefficients in
[−4, 4] (about 38 minutes on 20 cores) into `data/octics.json`:

```bash
.venv/bin/python build_database.py 4 --degree 8
```

Counts by coefficient bound H:

| H | polynomials | reducible | S₈ | A₈ | AGL₃(𝔽₂) | PGL₂(𝔽₇) | solvable | solvable share of irreducible |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 6,561 | 3,770 | 2,652 | 0 | 0 | 0 | 139 | 1 in 20 |
| 2 | 390,625 | 148,216 | 239,928 | 20 | 6 | 0 | 2,455 | 1 in 99 |
| 3 | 5,764,801 | 1,597,100 | 4,155,570 | 82 | 46 | 0 | 12,003 | 1 in 347 |
| 4 | 43,046,721 | 9,385,820 | 33,613,206 | 346 | 212 | 14 | 47,123 | 1 in 714 |

Solvable octics are far more common than solvable septics (1 in 208,507 at
H = 5): an even polynomial, a palindromic one, or a difference of squares over
a quadratic field is automatically imprimitive. The two largest solvable
groups account for most of them, S₄≀C₂ (29,102) and C₂≀S₄ (12,796), followed by
8T39 (2,020), C₂≀D₄ (1,380) and S₄×C₂ (765). Forty-one of the 50 groups occur
in the range. The nine that do not are C₈, Q₈, C₈⋊C₂, SL₂(𝔽₃), 8T33, 8T34,
PSL₂(𝔽₇) and the two primitive solvable groups, so no primitive solvable octic
has coefficients this small. No S₈ octic in the range has eight real roots.

All 47,695 irreducible octics with a group smaller than S₈ are stored, with a
sample of 312 S₈ octics. So that all 50 groups can be searched, the file also
holds 174 polynomials with larger coefficients, marked `"x": 1` with their
source in `"f"`: members of the cyclic, pure and primitive generator families,
and one or two examples of each remaining group (`EXAMPLES8` in
`build_database.py`: Dedekind's quaternion field, the classical SL₂(𝔽₃) and
PSL₂(𝔽₇) octics, square roots in cyclic quartic fields for C₈⋊C₂, and
conjugate A₄ quartics with a common resolvent cubic for 8T33 and 8T34). The
search includes them unless `extras=0`, and they are not part of the counts;
`build_database.py --degree 8 --extras-only` recomputes just those. Octic
records carry no complexity measure, so the search sorts them by coefficient
size only; the extra filter is the block structure (four blocks of two, two
blocks of four, or primitive), which is a property of the group.

A proper transitive subgroup of S₈ lies in A₈, S₄≀C₂, C₂≀S₄ or PGL₂(𝔽₇), so an
irreducible octic whose factor patterns modulo a few primes include, for each
of the four, a cycle type that group lacks is S₈; that settles almost every
octic in about a millisecond. Everything else goes through
`octic.galois_group`. The tests check two stored octics of every group, and
every hand-picked example, against prime statistics and resolvent factor
degrees, and re-classify every octic with coefficients in {−1, 0, 1} without
the builder's shortcut.

### Nonics

`nonic.py` decides solvability, names the Galois group among the 34 transitive
groups of degree 9, and writes the roots of a solvable nonic in radicals.

```bash
.venv/bin/python nonic.py 1 0 0 0 0 0 0 0 0 -2
```

**Which nonics are solvable.** Thirty of the 34 groups are solvable. Every
imprimitive group preserves three blocks of three roots and so lies in S₃≀S₃
(order 1296), which is solvable. Of the eleven primitive groups, the seven
inside AGL₂(𝔽₃) (order 432) are solvable: C₃²⋊C₄, M₉ = C₃²⋊Q₈,
C₃²⋊C₈ = AGL(1,9), C₃²⋊D₄ = S₃≀C₂, C₃²⋊SD₁₆ = AΓL(1,9), ASL₂(𝔽₃) and AGL₂(𝔽₃)
itself. PSL₂(𝔽₈), PΓL₂(𝔽₈), A₉ and S₉ are not.

**The group table and the descent.** `nonic_groups.py` holds the generators of
the GAP library [8] (keys `9T1` … `9T34`), and `build_nonic_groups.py` computes
the lattice of maximal transitive subgroups with an invariant for each edge, by
brute force over the 362,880 permutations of S₉ (a few seconds), into
`data/nonic_groups.json`:

```bash
.venv/bin/python build_nonic_groups.py
```

The group is then found exactly as for octics. The maximal transitive subgroups
of S₉ are A₉, S₃≀S₃ (index 280) and AGL₂(𝔽₃) (index 840); those of A₉ are
PΓL₂(𝔽₈) (two classes of index 120), the even part of S₃≀S₃ and ASL₂(𝔽₃). The
invariants are again small: Σ xᵢxⱼ over the pairs inside blocks for S₃≀S₃, and
Σ xᵢxⱼxₖ over the twelve lines of the affine plane for AGL₂(𝔽₃). For a typical
nonic, factor degrees modulo a few primes and the discriminant rule out all
three maximal subgroups of S₉, which proves S₉ without numerics.

Because a resolvent here can have 840 values, each is first evaluated in double
precision with a rigorous error bound. A value that cannot be an integer is
discarded; the few that can are recomputed with mpmath, and an integer value is
certified as for octics, through the integer ∏(n − Fⱼ). This made the slowest
cases about twenty times faster. The Tschirnhaus transformations reach degree 8,
because x⁹ = c makes every invariant of degree not divisible by 9 vanish.

**Radical formulas.**

- *Three blocks of three.* f(x) = ∏ (x³ − a(w)x² + b(w)x − c(w)) over the three
  roots w of a cubic W with rational coefficients. W, a, b and c are recovered
  exactly and the identity is verified as a resultant. Cardano's formula solves
  W; then, with x = a(w)/3 + u, each factor becomes u³ + pu + q = 0 with p and q
  in ℚ(w), and u = ζC − p/(3ζC) with C³ = −q/2 + √(q²/4 + p³/27) and ζ³ = 1. For
  a cubic in x³ this is just x = ζ·∛w.
- *The seven primitive solvable groups.* The normal subgroup V = C₃² acts on the
  roots as the translations of the plane 𝔽₃². For each of the eight non-trivial
  characters χ of V the Lagrange resolvent θ_χ = Σᵥ χ(v)·y_v has its cube in the
  fixed field of V. The characters form four pairs {χ, χ̄}; u = θ_χ³ + θ_χ̄³ and
  n = θ_χθ_χ̄ depend only on the pair, and the group permutes the pairs. So the
  four values of u are the roots of a quartic with rational coefficients
  (solved by Ferrari's method; for five of the seven groups its group lies in
  D₄ and square roots suffice), n is a polynomial in u, and
  θ_χ³ = (u + √(u² − 4n³))/2, θ_χ̄ = n/θ_χ. Then
  x_v = (Σy + Σ_χ χ̄(v)θ_χ)/9: every root is a rational number plus eight cube
  roots T_k and R_k = n_k/T_k with cube roots of unity in front. Only nine of
  the 81 ways of choosing the cube roots give roots of f, so the page lists
  all nine roots explicitly, with principal values for every radical. When a
  pair of resolvents vanishes (this happens for C₃²⋊C₄) those terms are
  dropped and the quartic becomes a quadratic.

The first decomposition is exact; both formulas are checked numerically against
the roots to 45 digits or more. One trap found in testing: a radicand that is
exactly a negative real number must be treated as real before taking the
principal root, otherwise rounding noise in its imaginary part picks the branch.

**Checks.** As for octics, the tests validate the classifier independently:
against published examples (x⁹ − 2, the cyclic fields of conductor 19 and 27,
the Hilbert class field of ℚ(√−199) for D₉, and number fields whose group label
was read from the LMFDB for 9T9, 9T14, 9T23, 9T27 and 9T32); against
factor-degree statistics over the primes between 400 and 6000; and against the
factor degrees of the resolvents of sums of two and three roots. The cycle-type
statistics separate every pair of the 32 groups below A₉ except 9T12 and 9T13,
which the 3-set resolvent separates.

Reducible nonics are solved factor by factor with the solvers for degrees 1 to 8.

#### Nonic families

- **Cubic in x³**, **pure** and **cubic of a cubic**
  (h³ + ah² + bh + c with h = x³ + dx² + ex): the imprimitive constructions. The
  last gives S₃≀S₃ in general.
- **De Moivre**: x⁹ − 9ax⁷ + 27a²x⁵ − 30a³x³ + 9a⁴x − b, with x = u + a/u and u⁹ a
  root of t² − bt + a⁹; the group is C₉⋊C₆ of order 54 in general.
- **Cyclic**: the polynomial of the nine Gaussian periods of conductor 27 or a
  prime n ≡ 1 (mod 9), up to 199.
- **Two cyclic cubics**: the nine sums α + β of roots of two of Shanks's
  simplest cubics x³ − ax² − (a + 3)x − 1, computed exactly in the browser from
  power sums; the group is C₃ × C₃.
- **Three-division.** For the elliptic curve y² = x³ + Ax + B through
  Q = (t, s), the x-coordinates of the nine points P with 3P = Q are the roots
  of xψ₃² − ψ₂ψ₄ − tψ₃² (ψₙ the division polynomials). The nine points differ
  by points of order 3, which form a plane over 𝔽₃, so the group consists of
  affine maps: AGL₂(𝔽₃) in general, and C₃²⋊SD₁₆ for curves y² = x³ + Ax. The
  tests triple the points numerically to confirm the polynomial.
- **Primitive, order 36 and order 72.** Start from a cyclic field of degree
  m = 4 or 8 with Gaussian periods η₀ … η_{m−1}, and put γⱼ = t + ηⱼ + ω,
  γ̄ⱼ = t + ηⱼ + ω². Let the cycle act on 𝔽₃² through a matrix M of order m. For
  a vector v let B_v = ∏ⱼ γⱼᵃ γ̄ⱼᵇ with (a, b) = (0, 0), (1, 2) or (2, 1) when the
  first coordinate of M⁻ʲv is 0, 1 or 2. Then B_v·B_w = B_{v+w}·c³ with c an
  explicit product of the γ, so cube roots θ_v can be chosen with
  θ_v·θ_w = θ_{v+w}·c; nine choices exist, and the nine sums Σ_{v≠0} θ_v are the
  roots of a nonic with group C₃²⋊C₄ or C₃²⋊C₈. This is the analogue of the
  octic construction, with cube roots in place of square roots. The
  coefficients outgrow double precision, so the page uses a table computed to
  600 digits by `build_database.primitive_table`; the tests recompute it.

#### Nonic database

`build_database.py` classified all 40,353,607 monic nonics with coefficients in
[−3, 3] (about 30 minutes on 22 cores) into `data/nonics.json`:

```bash
.venv/bin/python build_database.py 3 --degree 9
```

Counts by coefficient bound H:

| H | polynomials | reducible | S₉ | A₉ | PΓL₂(𝔽₈) | PSL₂(𝔽₈) | solvable | solvable share of irreducible |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 19,683 | 11,023 | 8,640 | 4 | 0 | 0 | 16 | 1 in 541 |
| 2 | 1,953,125 | 715,279 | 1,237,504 | 48 | 0 | 0 | 294 | 1 in 4,210 |
| 3 | 40,353,607 | 10,776,427 | 29,574,004 | 220 | 0 | 0 | 2,956 | 1 in 10,006 |

Solvable nonics are much rarer than solvable octics (1 in 347 at H = 3): a
nonic has to be a cubic of a cubic, or affine, and neither happens by accident
as easily as an even polynomial does. S₃≀S₃ accounts for 2,406 of the 2,956,
followed by S₃≀C₃ (168), 9T24 (148), C₃²⋊D₄ (84), C₃²⋊D₆ (40) and S₃×S₃ (36).
Only 18 of the 34 groups occur in the range. The primitive solvable ones that
do are C₃²⋊D₄ (84) and AGL₂(𝔽₃) (2); neither PSL₂(𝔽₈) nor PΓL₂(𝔽₈) occurs, and
no nonic in the range, of any group, has nine real roots.

All 3,176 irreducible nonics with a group smaller than S₉ are stored, with a
sample of 300 S₉ nonics. So that all 34 groups can be searched, the file also
holds 416 polynomials with larger coefficients, marked `"x": 1` with their
source in `"f"`: members of the De Moivre, pure, cyclic, two-cubics,
three-division and primitive generator families, and one or two examples of
each remaining group (`EXAMPLES9` in `build_database.py`). The examples for
C₃²⋊C₄, M₉, ASL₂(𝔽₃), PSL₂(𝔽₈) and PΓL₂(𝔽₈) are number fields from the LMFDB;
the others were found by sampling structured nonics (the Hilbert class field of
ℚ(√−199) for D₉, cyclic cubic extensions of cyclic cubic fields for the three
groups of order 27 and 81, cubics in x³, a norm from a cubic field). The search
includes them unless `extras=0`, and they are not part of the counts;
`build_database.py --degree 9 --extras-only` recomputes just those. As for
octics, the search sorts by coefficient size only, and the extra filter is the
block structure (three blocks of three, or primitive).

A proper transitive subgroup of S₉ lies in A₉, S₃≀S₃ or AGL₂(𝔽₃), so an
irreducible nonic whose factor patterns modulo a few primes include, for each
of the three, a cycle type that group lacks is S₉; in the same way a square
discriminant together with types outside PΓL₂(𝔽₈), the even part of S₃≀S₃ and
ASL₂(𝔽₃) gives A₉. Everything else goes through `nonic.galois_group`. The tests
check two stored nonics of every group, and every example, against prime
statistics and resolvent factor degrees, and re-classify every nonic with
coefficients in {−1, 0, 1} without the builder's shortcut.

### Decics

`decic.py` decides solvability, names the Galois group among the 45 transitive
groups of degree 10, and writes the roots of a solvable decic in radicals.

```bash
.venv/bin/python decic.py 1 0 0 0 0 0 0 0 0 0 -2
```

**Which decics are solvable.** Twenty-four of the 45 groups are solvable, and
all of them are imprimitive: the nine primitive groups of degree 10 (A₅ and S₅
acting on the ten pairs from five things, PSL₂(𝔽₉) ≅ A₆, PGL₂(𝔽₉), M₁₀, S₆,
PΓL₂(𝔽₉), A₁₀ and S₁₀) all contain a non-abelian simple group. So, unlike in
degrees 7, 8 and 9, there is no "affine" case. A solvable group preserves five
blocks of two roots and permutes them through a subgroup of F₂₀ (it then lies
in C₂≀F₂₀, of order 640), or preserves two blocks of five and acts on each
through a subgroup of F₂₀ (it then lies in F₂₀≀C₂, of order 800). Five groups
(C₁₀, D₅, D₁₀, F₂₀ and F₂₀×C₂) do both; eight have only the pairs and eleven
only the halves. Preserving blocks is not enough here: C₂≀S₅ and S₅≀C₂ preserve
them and are not solvable, which is why 21 groups are unsolvable against 4 or 5
in the previous degrees.

**The group table and the descent.** `decic_groups.py` holds the generators of
the GAP library [8] (keys `10T1` … `10T45`), and `build_decic_groups.py`
computes the lattice of maximal transitive subgroups with an invariant for each
edge into `data/decic_groups.json` (under three minutes on 20 cores):

```bash
.venv/bin/python build_decic_groups.py
```

S₁₀ has 3,628,800 elements, too many to enumerate comfortably in Python, so the
conjugates of each group are found as an orbit instead: a conjugate is
recognised by the set of its elements of a few rare cycle types (enough of them
to generate it), and the orbit of that set under two generators of S₁₀ is the
whole conjugacy class (90,720 conjugates for C₁₀, 126 for S₅≀C₂).

The group is then found exactly as for octics and nonics. The maximal
transitive subgroups of S₁₀ are A₁₀, S₅≀C₂ (index 126), C₂≀S₅ (index 945) and
PΓL₂(𝔽₉) (index 2520); those of A₁₀ are the even parts of the two wreath
products and M₁₀. The invariants are small: Σ xᵢxⱼ over the pairs inside blocks
for both wreath products, and Σ xₐx_bx_cx_d over the thirty circles of the
inversive plane on the projective line over 𝔽₉ for PΓL₂(𝔽₉) and M₁₀. Three
index-2 subgroups need invariants that see a sign on each block: for example
the monomial x₁x₂²x₃³x₄⁴ · x₆x₇²x₈³x₉⁴ summed over the subgroup of S₅≀C₂ whose
two permutations have the same sign (essentially the product of the two block
discriminants). For a typical decic, factor degrees modulo a few primes and the
discriminant rule out all four maximal subgroups of S₁₀, which proves S₁₀
without numerics. The Tschirnhaus transformations reach degree 9, because
x¹⁰ = c makes every invariant of degree not divisible by 10 vanish.

**Radical formulas.**

- *Five blocks of two.* f(x) = ∏ (x² − a(w)x + b(w)) over the five roots w of a
  quintic W with rational coefficients. W, a and b are recovered exactly and
  the identity is verified as a resultant. W has group C₅, D₅ or F₂₀, so
  `quintic.py` solves it: w = c + Σⱼ ζᵏρⱼ with ρⱼ fifth roots. The quadratic
  formula then gives x = a(w)/2 ± √(a(w)²/4 − b(w)). For x¹⁰ − 2 this is just
  x = ±√w with w⁵ = 2.
- *Two blocks of five only.* f = g·ḡ with g a quintic over ℚ(√D) and ḡ its
  conjugate; the coefficients are recovered exactly and the product is
  verified in exact arithmetic. Over ℚ(√D) the group of g lies in F₂₀. Number
  the roots of g so that a 5-cycle of the group is x_k ↦ x_{k+1} and form the
  Lagrange resolvents r_j = Σ_k ζ^{jk}x_k. The cycle multiplies r_j by a fifth
  root of unity, so u = r_j⁵ + r_{5−j}⁵ and n = r_j·r_{5−j} are fixed by it, and
  the rest of the group can only exchange the two pairs {1, 4} and {2, 3}. So
  u and n lie in ℚ(√D) or in a quadratic extension of it, and they are
  recognised there as exact numbers. Then r_j⁵ = (u + √(u² − 4n⁵))/2,
  r_{5−j} = n/r_j, and x_k = (Σx + Σ_j ζ^{−jk}r_j)/5: every root is a number of
  ℚ(√D) plus fifth roots T and R = n/T with fifth roots of unity in front. Only
  five of the 25 ways of choosing the fifth roots give roots of g, so the page
  lists all ten roots explicitly, with principal values for every radical.
  When one resolvent of a pair vanishes the formula collapses: the roots of
  x¹⁰ − 2x⁵ − 2 come out as ζᵏ·⁵√(1 ± √3).

Both decompositions are exact; both formulas are checked numerically against
the roots to 45 digits or more. A group with both kinds of blocks uses the
first form, which reuses the simplified radicals of the quintic solver.

**Checks.** The classifier is validated independently of its own method.
*Published examples*: x¹⁰ − 2, the 11th cyclotomic field, the fifth roots of the
golden ratio, and ten number fields whose group label was read from the LMFDB
(two each for C₅²⋊C₈, 10T28, PGL₂(𝔽₉), M₁₀ and PΓL₂(𝔽₉); all fifty fields
fetched for those five groups agree with the solver). *Constructions with a
known group*: the sums of two roots of a quintic with group S₅ or A₅ (the
action on pairs), a root of a quintic plus a square root (a product with C₂),
a quintic in x². *Prime statistics*: the 43 groups below A₁₀ all have different
cycle-type distributions (no pair needs a further resolvent, unlike 9T12 and
9T13), so for each test polynomial the factor degrees modulo the primes between
400 and 6000 are scored against all 45 distributions and the best fit must be
the solver's group, by a margin. During development 515 decics covering all 45
groups passed this check, and the full solver verified a radical formula for
every solvable one. The tests also compare the factor degrees of the resolvent
of sums of two roots with the orbit lengths on 2-sets.

Reducible decics are solved factor by factor with the solvers for degrees 1 to 9.

#### Decic families

- **Quadratic in x⁵** (x¹⁰ + ax⁵ + b), **pure** (x¹⁰ − a): two blocks of five;
  order 200 and F₂₀×C₂ in general.
- **De Moivre's quintic in x²**: x¹⁰ − 5ax⁶ + 5a²x² − b, so x² = s + a/s with s⁵
  a root of t² − bt + a⁵. The group is C₂≀F₂₀ of order 640 in general, the
  largest solvable group with five blocks of two.
- **De Moivre**: x¹⁰ − 10ax⁸ + 35a²x⁶ − 50a³x⁴ + 25a⁴x² − 2a⁵ − b, with
  x = u + a/u and u¹⁰ a root of t² − bt + a¹⁰; F₂₀×C₂ in general.
- **Cyclic**: the polynomial of the ten Gaussian periods of a prime conductor
  n ≡ 1 (mod 10), from 11 (the cyclotomic polynomial itself) to 191.
- **Cyclic quintic in x²**: L_n(x² − c) with Emma Lehmer's cyclic quintic L_n;
  C₂≀C₅ of order 160 in general.
- **Cyclic, dihedral and De Moivre quintics over ℚ(√d)**: the product of a
  quintic with a parameter in a quadratic field and its conjugate. Lehmer's
  quintic with n = a + b√d gives C₅≀C₂ (order 50); Brumer's quintic with
  s = a + √d gives D₅≀C₂ (order 200); De Moivre's quintic with constant term
  b + √d gives a group of order 400.
- **Dihedral, D₁₀**: the ten numbers α ± √d for the roots α of Brumer's quintic.
- **Sums of two roots**: the ten sums αᵢ + αⱼ of roots of De Moivre's quintic,
  computed from power sums; the group is F₂₀ acting on ten points.

All of this is exact integer arithmetic in the browser (BigInt), and the tests
run the same JavaScript under Node against `build_database.family10`.

#### Decic database

`build_database.py` classified all 9,765,625 monic decics with coefficients in
[−2, 2] (about 12 minutes on 22 cores) into `data/decics.json`:

```bash
.venv/bin/python build_database.py 2 --degree 10
```

Counts by coefficient bound H:

| H | polynomials | reducible | S₁₀ | A₁₀ | S₅≀C₂ | C₂≀S₅ | solvable | solvable share of irreducible |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 59,049 | 32,511 | 26,072 | 0 | 52 | 262 | 4 | 1 in 6,635 |
| 2 | 9,765,625 | 3,474,111 | 6,279,626 | 24 | 5,556 | 4,655 | 40 | 1 in 157,288 |

Solvable decics are far rarer than solvable nonics: an even polynomial g(x²) or
a product of two conjugate quintics is common enough (C₂≀S₅ and its even part
account for 6,053 decics, S₅≀C₂ for 5,556), but the quintic inside must be
solvable as well. The 40 solvable ones are C₂≀D₅ (18), F₂₀×C₂ (6), C₂⁴⋊D₅ (6),
10T17 (4), C₁₀ (2), F₂₀ (2), 10T25 (1) and C₂≀F₂₀ (1). Nineteen of the 45 groups
occur in the range; none of the three groups around A₆ that need the projective
line (PGL₂(𝔽₉), M₁₀, PΓL₂(𝔽₉)) does, and no decic in the range, of any group,
has ten real roots.

All 11,888 irreducible decics with a group smaller than S₁₀ are stored, with a
sample of 450 S₁₀ decics. So that all 45 groups can be searched, the file also
holds 1,280 polynomials with larger coefficients, marked `"x": 1` with their
source in `"f"`: members of the generator families, and one or two examples of
each of the 16 remaining groups (`EXAMPLES10` in `build_database.py`). The
examples for C₅²⋊C₈, 10T28, PGL₂(𝔽₉), M₁₀ and PΓL₂(𝔽₉) are number fields from
the LMFDB; the others were found by sampling structured decics (differences and
sums of two roots of a quintic, norms from quintic fields, the ten ways to
split the roots of a sextic into two triples for A₆ and S₆, norms of quintics
over a quadratic field for the groups with two blocks of five). The search
includes them unless `extras=0`, and they are not part of the counts;
`build_database.py --degree 10 --extras-only` recomputes just those. The search
sorts by coefficient size only, and the extra filter is the block structure
(five blocks of two, two blocks of five, or primitive).

A proper transitive subgroup of S₁₀ lies in A₁₀, S₅≀C₂, C₂≀S₅ or PΓL₂(𝔽₉), so an
irreducible decic whose factor patterns modulo a few primes include, for each of
the four, a cycle type that group lacks is S₁₀; in the same way a square
discriminant together with types outside the even parts of the two wreath
products and outside M₁₀ gives A₁₀. Everything else goes through
`decic.galois_group`. The tests check two stored decics of every group, and
every example, against prime statistics, and re-classify samples of the range
(all the even decics with coefficients in {−1, 0, 1} among them) without the
builder's shortcut.

### Degrees 11 to 60

Above degree 10 the method used so far stops scaling: degree 12 already has 301
transitive groups, degree 16 has 1,954, and telling the affine group of order
110 apart from S₁₁ directly would need a resolvent with 362,880 values.
`general.py` therefore does not try to identify the group. It gives a verdict
only when one of the following arguments proves it, and says "not decided"
otherwise. A reducible polynomial is handled factor by factor; factors of
degree up to 10 go to the complete solvers.

**Shapes that are solvable by construction**

- *Pure equations* a(x + s)ⁿ = b.
- *De Moivre equations* D_n(x + s, α) = t, where D_n is the Dickson polynomial
  with D_n(u + α/u) = uⁿ + (α/u)ⁿ. The substitution x + s = u + α/u gives a
  quadratic for uⁿ, so x = −s + ζʲU + α/(ζʲU) with U an n-th root; the formula
  is written out and checked numerically.
- *Cyclotomic polynomials* Φ_m, and the minimal polynomials of 2cos(2π/m): the
  Galois group is abelian.
- *Compositions* f = g(h₁(h₂(…))). `general.decompose` finds a complete
  decomposition by the method of Kozen and Landau [14] (SymPy's `decompose`
  misses some, for example g(D₇(x))). f is solvable when g is and every inner
  layer h(z) = y can be solved for z by radicals: degree at most 4, a pure
  power, or De Moivre's shape. f is not solvable when g is not.
- *Reciprocal polynomials* f(x) = xᵐ g(x + c/x): f is solvable exactly when g
  is, because x is recovered from x + c/x by a quadratic equation.

**Proofs that there is no formula**

- *Cycle types.* By Dedekind's theorem the degrees of the irreducible factors
  of f modulo a prime (not dividing the discriminant) are the cycle lengths of
  an element of the Galois group. Up to 120 primes are used.
- *Primitivity.* A permutation that preserves blocks of size b moves whole
  blocks; where it cycles k blocks, its cycles on those kb points have lengths
  divisible by k. If, for every divisor b of n, some cycle type found cannot be
  arranged that way, the group is primitive.
- *Jordan's theorem* [11]: a primitive group of degree n containing a cycle of
  prime length at most n − 3 contains Aₙ. The discriminant (or an odd cycle
  type) then separates Aₙ from Sₙ. This settles almost every polynomial:
  xⁿ − x − 1 is recognised as Sₙ after a handful of primes for every n tried.
- *Galois's description of primitive solvable groups* [12]: such a group has
  prime-power degree pᵏ and consists of affine maps of 𝔽ₚᵏ, so every power of
  every element fixes 0 or a power of p points. A primitive group of degree 12,
  say, is therefore not solvable, and neither is a primitive group of degree 11
  containing an element that fixes exactly three roots. This proves
  unsolvability for groups such as M₁₁ without identifying them.
- *One block of a composition.* If f = P(h(x)) and y is a root of P, the
  symmetries that fix y permute the roots of h(x) = y. For a prime p and a root
  b of P modulo p, the factor degrees of h(x) − b modulo p are cycle types of
  that smaller group, and the same primitive-group arguments apply to it. This
  is how (x⁵ − x − 1)³ − 2 is proved unsolvable.

**Prime degree p (up to 31)**

By Burnside's theorem [13] a transitive group of prime degree is solvable or
doubly transitive, and by Galois a solvable one is C_p ⋊ C_d inside AGL(1, p).
To prove solvability it is enough to show that the polynomial R with roots
x_i + c·x_j (ordered pairs, degree p(p − 1)) is reducible. Generic factoring of
R is far too slow, so the one factor that an affine group would produce is
computed directly: modulo a prime ℓ for which f stays irreducible the
Frobenius element is a p-cycle; its lift to ℤ_ℓ[t]/(f) labels the roots
t_k = σᵏ(t); and the product of the minimal polynomials of t + c·t_k over the k
in the subgroup of order d of (ℤ/p)^× is the candidate factor. It is computed
modulo a power of ℓ beyond twice its largest possible coefficient and tested
by exact division. The smallest d that works is the order of the point
stabiliser, which names the group: C₁₁, D₁₁, C₁₁ ⋊ C₅, C₁₉ ⋊ C₉ and so on.

**What is left undecided**

- Prime degree when everything points to the full group AGL(1, p), which is
  doubly transitive: a Tschirnhaus transform of x¹¹ − 2 is reported as
  "undecided, very probably solvable". (x¹¹ − 2 itself is a pure equation.)
- Imprimitive groups that do not come from a composition of polynomials, such
  as the minimal polynomial of ⁴√2 + ³√3 (degree 12).
- Primitive groups of prime-power degree that pass the fixed-point test, and
  primitive groups whose primitivity no single cycle type reveals (S₆ acting on
  the 15 pairs of roots of a sextic).
- Prime degree above 31, or with coefficients so large that the factor test
  would take more than a few seconds.

An undecided result lists the most frequent factor-degree patterns, so the
evidence is visible. For a solvable result the page shows how the roots are
written (explicitly for pure and De Moivre equations, layer by layer for
compositions and reciprocal polynomials, with a button that opens the smaller
polynomial); for prime degree it only states the Lagrange-resolvent form. The
group view, Generate and Search remain limited to degrees up to 10.

Timings: a fraction of a second for most inputs, about 1.5 s for x⁴⁰ − x − 1,
3.5 s at degree 60, and up to about 6 s for the prime-degree test at degrees
23 to 31.

### Degrees 1 to 4

`lowdegree.py` solves these with the branch-explicit Cardano and Ferrari
routines from `quintic.py`, factor by factor when the polynomial is reducible.
The Galois group of an irreducible cubic is C₃ or S₃ according to whether the
discriminant is a square. For an irreducible quartic it is read off from the
resolvent cubic and the discriminant (irreducible resolvent: A₄ or S₄; three
rational roots: V₄; exactly one: C₄ if the quartic factors over Q(√D), else
D₄), and the solver refuses to answer if SymPy's `galois_group` disagrees. The
proof shown on the page follows the same steps.

For the group view, the action on the listed roots needs no search in most
cases: C₂, C₃, S₃, V₄, A₄ and S₄ are normal in the symmetric group, so they are
the same permutations whatever the numbering. For D₄ and C₄ the group is fixed
by which pairing {a,b},{c,d} of the roots makes x_a·x_b + x_c·x_d equal to the
rational root of the resolvent cubic: D₄ is the stabiliser of that pairing and
C₄ its cyclic subgroup of order 4.

### Not implemented

Polynomials of degree 61 or more; above degree 10, identification of the
Galois group in general, radical formulas for prime degree, the group view,
Generate and Search; algebraic (non-rational)
coefficients, explicit splitting-field computations, and a general
Bring–Jerrard reduction (special functions are offered only when a quintic
already has the form x⁵ + px + q) are outside what this project does.

### Run it in a container

With Docker:

```bash
docker compose up --build -d
```

or with Podman (this is how the image was built and tested here):

```bash
podman build -t quintic-solver .
```

```bash
podman run -d --name quintic -p 8000:8000 --read-only --tmpfs /tmp --cap-drop ALL quintic-solver
```

Then open <http://localhost:8000>. The image (about 210 MB) runs Gunicorn as a
non-root user on a read-only filesystem and serves its own copy of KaTeX, so the
page needs no third-party requests. The KaTeX download in the build is pinned by
SHA-256, checked against the npm registry's published hash.

Settings (environment variables, see `docker-compose.yml`):

| variable | default | meaning |
| --- | --- | --- |
| `PORT` | `8000` | port inside the container |
| `QUINTIC_PORT` | `8000` | host port published by `docker compose` |
| `WEB_CONCURRENCY` | `3` | worker processes; each serves one request at a time |
| `QUINTIC_SOLVE_TIMEOUT` | `20` | seconds allowed per solve |
| `QUINTIC_PROVE_TIMEOUT` | `90` | seconds allowed for the exact proof |

Every computation runs in a child process that is killed at its time limit, so
a pathological input returns an error instead of hanging a worker. There is no
rate limiting or authentication; put a reverse proxy in front for TLS and
request limits before exposing it to the internet.

### Run it without a container

```bash
.venv/bin/python app.py
```

This serves on <http://127.0.0.1:8000> with Flask's development server and
loads KaTeX from the jsDelivr CDN (the container bundles it instead).
`pip install -r requirements.txt` recreates the environment elsewhere.

### API

```bash
curl -s -X POST localhost:8000/api/solve -H 'Content-Type: application/json' -d '{"coeffs":["1","0","0","0","15","12"]}'
```

| endpoint | purpose |
| --- | --- |
| `POST /api/solve` | the analysis as JSON with LaTeX strings, including the proof steps; two to 61 coefficients (degree 1 to 60), highest degree first; from degree 11 the result has `kind: "general"` and a `verdict` of `solvable`, `unsolvable` or `undecided` |
| `POST /api/prove` | same body; `{"status": "verified" \| "failed" \| "timeout" \| "not_applicable"}` |
| `POST /api/formats` | body adds `"digits"` (10–2000); RootOf boxes, decimals, special functions; degree at most 20 |
| `GET /api/search` | `degree` (5 to 10), `group`, `real`, `maxh`, `sort`, `limit`, `offset`, `random`; `nested` for quintics, `structure` for sextics, octics, nonics and decics, `cubic` for septics, `extras` for septics, octics, nonics and decics |
| `GET /api/stats` | `degree`; cumulative group counts by coefficient bound |
| `GET /healthz` | liveness probe |

## Command line

```bash
.venv/bin/python quintic.py 1 0 0 0 15 12
```

```bash
.venv/bin/python quintic.py 1 0 0 0 -5 12 --format latex --verbose
```

```bash
.venv/bin/python quintic.py 2 0 0 0 0 -1/3 --prove --cross-check
```

Coefficients are given highest degree first and may be integers, fractions
(`-1/3`) or decimals (`0.25`, read exactly as 1/4).

The other solvers are called the same way (`sextic.py` … `decic.py`), and
`general.py` takes 12 to 61 coefficients:

```bash
.venv/bin/python general.py 1 -1 0 5 0 0 8 6 -1 1 3 1
```

| option | effect |
| --- | --- |
| `--format pretty\|plain\|latex` | 2-D Unicode (default), one-line, or LaTeX output |
| `--all-roots` | also print every root with zeta written out in radicals |
| `-v`, `--verbose` | show discriminant, the sextic resolvent and its rational root |
| `--prove` | exact proof: compute the minimal polynomial of the radical expression symbolically and compare with f (can be slow; `--prove-timeout SEC`) |
| `--cross-check` | compare the Galois group with SymPy's independent `galois_group` |
| `--digits N` | digits shown for numerical values |

As a library:

```python
from quintic import solve_quintic, report
res = solve_quintic([1, 0, 0, 0, 15, 12])
res.solvable        # True
res.galois_group    # 'F20'
res.roots[0]        # SymPy expression for the real root
print(report(res))
```

Requirements: Python 3.9+, SymPy (1.12+ for `--cross-check`) and mpmath; the
web app adds Flask and Gunicorn (`requirements.txt`). A virtualenv with all of
them is in `.venv`. Tests: `.venv/bin/python -m pytest -q`.

## Example

Abridged output:

```
$ python quintic.py 1 0 0 0 15 12
Irreducible over Q.
Galois group: F20 = AGL(1,5), Frobenius group of order 20
SOLVABLE BY RADICALS: YES

  x0 = ρ₁ + ρ₂ + ρ₃ + ρ₄,   x1 = ζ⁴ρ₁ + ζ³ρ₂ + ζ²ρ₃ + ζρ₄,  ...

  ρ₁ = -(1800√10 - 5625)^(1/5) / 5      ρ₂ = -(1875 - 525√10)^(1/5) / 5
  ρ₃ = -(1875 + 525√10)^(1/5) / 5       ρ₄ =  (5625 + 1800√10)^(1/5) / 5
```

## Method

**Reducible quintics.** Every irreducible factor has degree at most 4, so the
polynomial is solvable. Quadratic factors use the quadratic formula; cubic and
quartic factors use Cardano and Ferrari with every square/cube-root branch
chosen explicitly (real cube roots when a cubic has one real root, a positive
real root of the resolvent cubic for quartics). Long outputs are printed with
shared sub-expressions named `t0, t1, ...`.

**Irreducible quintics.** These are solvable exactly when the Galois group is
conjugate to a subgroup of the Frobenius group F20 = AGL(1,5), i.e. is C5, D5
or F20; otherwise it is A5 or S5.

1. *Integer model.* Substituting y = a5·x (after clearing denominators) gives a
   monic integer polynomial h(y) whose roots are algebraic integers.

2. *Sextic resolvent* (Dummit [1]). For an ordering y0..y4 of the roots put

       θ = Σ_i  y_i² ( y_{i+1} y_{i-1} + y_{i+2} y_{i-2} )      (indices mod 5).

   θ is fixed by exactly the copy of F20 acting affinely on the indices, so it
   takes six values under S5, and Π(X − θ_k) has integer coefficients. They
   are recovered by computing the roots to 80+ digits and rounding, which is
   exact because the true values are integers and the error is controlled
   (the computation is repeated at doubled precision if any value is not
   within 10^(−precision/3) of an integer). The quintic is solvable iff this
   sextic has an integer root; that test is done in exact integer arithmetic.
   For x⁵ + ax + b the result is checked in the test suite against Dummit's
   closed form of the resolvent.

   A *simple* integer root proves the Galois group lies in the corresponding
   F20 and identifies the pentagonal ordering of the roots. A *repeated*
   rational root would prove nothing, so in that case the program re-runs the
   test on a Tschirnhaus transform φ(y_i) of the roots (y² + y, y² − y, ...)
   until the root is simple. This makes the criterion self-contained rather
   than dependent on the separability claim in [1] (whose proof needed a
   later patch, see the note under [1]).

3. *Which group.* F20 if the discriminant is not a square. Otherwise C5 or D5,
   separated by the invariant A − B with A = Σ y_i² y_{i+1}, B = Σ y_i² y_{i−1}:
   (A − B)² is an integer, and it is a perfect square iff the group is C5.

4. *Radical expression.* With ζ = e^{2πi/5} and the ordering from step 2, the
   Lagrange resolvents r_j = Σ_i y_i ζ^{ij} (j = 1..4) satisfy r_j⁵ = R_j, and
   {R_1,..,R_4} is stable under the Galois group, which acts on the index j
   through a subgroup of the cyclic group (Z/5)^×. Hence R_1 + R_4, R_1·R_4,
   R_2 + R_3, R_2·R_3 lie in a single quadratic field Q(√d) and are conjugate
   in pairs. Their sums and products are integers, again recovered by certified
   rounding, which gives every R_j exactly in the form

       R_j = u + v√d ± √(α + β√d),        u, v, α, β rational,

   and then

       x_m = −a4/(5 a5) + (1/(5 a5)) Σ_j ζ^{−jm} · R_j^{1/5}.

   This is the classical route of Lagrange/Malfatti that Dummit [1] and
   Lazard [2] make explicit; here the field arithmetic is replaced by exact
   recognition of integers from high-precision numerics, which avoids their
   very large closed formulas.

5. *Simplification.*
   - rational fifth powers are extracted from each radicand, so the radicands
     have integer coefficients and are fifth-power-free over Q;
   - square factors are pulled out of the inner square root and it is denested
     when possible (`sqrtdenest`); if it is rational it is absorbed;
   - zero resolvents are dropped (e.g. x⁵ − 2 gives the single term 2^(1/5));
   - if the quintic has exactly one real root, the ordering is rotated so that
     all r_j are real: the real root is then a sum of real fifth roots of real
     numbers, with no ζ anywhere;
   - if all five roots are real (casus irreducibilis) no real-radical form
     exists; the principal complex fifth roots and the needed power of ζ are
     stated explicitly.

6. *Verification.* Every radical expression is evaluated to 60+ digits and
   compared with the numerical roots. `--prove` adds a fully symbolic
   check via SymPy's `minimal_polynomial`.

### What is and is not proved

- "Not solvable" rests on the integer resolvent having no integer root. The
  resolvent's coefficients come from certified rounding of high-precision
  numerics, not from interval arithmetic; the guard (agreement with an integer
  to a third of the working precision, at 80+ digits) makes a wrong rounding
  astronomically unlikely but it is not a formal proof.
- "Solvable" is confirmed twice: by the resolvent and by the radical
  expressions actually matching the roots to ~45+ digits. Use `--prove` for a
  purely symbolic confirmation. Timings seen here: about 2 s for x⁵ + 15x + 12
  (F20), about 65 s for x⁵ − 5x + 12 (D5), and no result within 150 s for the
  C5 example x⁵ + x⁴ − 4x³ − 3x² + 3x + 1.
- Simplification is limited to the steps in 5. The radicands are not reduced
  modulo fifth powers of *irrational* elements of the resolvent field, so a
  shorter equivalent expression can exist.
- Coefficients must be rational. Floating-point input is converted to the
  exact rational it denotes, and solvability is a property of that exact
  polynomial.
- Above degree 10 the verdicts rest on exact computations (factorisations
  modulo primes, polynomial identities, exact division) together with the
  theorems of Dedekind, Jordan, Galois and Burnside. Two numerical steps
  remain: the pair resolvent of the prime-degree test is built from numerical
  roots and rounded (each coefficient must agree with an integer to 64 bits
  beyond the working size), and De Moivre's formula is checked against the
  roots numerically. "Not decided" means exactly that: no claim is made, and
  the phrase "very probably solvable" in such a result is evidence from 120
  primes, not a proof.

## Tests

`test_general.py` (91 tests) covers the degree-independent arguments. With no
table of groups above degree 10, they are validated where the truth is known:
the block test against the complete cycle-type lists of the wreath products of
degree 8, 9 and 10 (it must accept exactly their cycle types); the fixed-point
test against the affine groups of degree 5, 7, 8 and 9; and the whole pipeline
run on polynomials of degree 5 to 10 from the databases, where it must never
contradict the group found by the complete solvers (cycle-type arguments on 6
polynomials per octic, nonic and decic group; the prime-degree test on quintics
and septics, where it must name C₅, D₅, C₇, D₇ and C₇ ⋊ C₃ and leave F₂₀ and
F₄₂ open; compositions and reciprocal polynomials against the sextic to decic
solvers). In higher degree it uses classical families: xⁿ − x − 1 (Sₙ) for ten
degrees up to 40, Schur's truncated exponential series (A₁₂, A₁₆, S₁₃, S₁₄),
Gaussian periods of degree 11 to 23 (cyclic), a class-field polynomial with
group D₁₁ and Tschirnhaus transforms of it, De Moivre equations with groups of
order 55 and 171, cyclotomic and real cyclotomic polynomials, an M₁₁
polynomial, S₇ and A₇ on 21 pairs, and the cases that must stay undecided. The
affine factor is checked by an independent division and the pair resolvent
against an exact resultant; the decomposition routine is compared with random
compositions; and every "Higher" example chip on the page must give the
verdict its tag promises.

`test_decic.py` (103 tests) covers the table of 45 groups (orders,
transitivity, solvability from the derived series, parity, which block systems
each has, that all 43 groups below A₁₀ have different cycle statistics) and the
lattice data; Galois groups of 15 decics known from elsewhere, ten of them
LMFDB fields, and of decics whose group follows from their construction;
agreement with prime statistics and with the resolvent of sums of two roots,
and the fact that a neighbouring group fails those checks; the descent
certificates and the double-precision screen against full precision; the
radical formulas of both kinds for 21 decics in 19 solvable groups, with the
exact decomposition re-derived and the formulas evaluated from their
definitions with principal roots; the group action on the listed roots;
non-monic and rescaled inputs, reducible decics (including a nonic factor with
a primitive solvable group), proofs and the API; the generator families (the
browser code run under Node against the Python constructions, the ingredients
against their defining formulas, the group of a member of each); and the decic
database (totals, a sample of every group, the examples of the rare groups,
re-classification without the builder's shortcut) with the degree-10 search and
statistics API.

`test_nonic.py` (89 tests) covers the table of 34 groups (orders, transitivity,
solvability from the derived series, parity, pairwise non-conjugacy), the
affine structure of the seven primitive solvable groups, and the lattice data;
Galois groups of 16 nonics known from elsewhere, ten of them LMFDB fields;
agreement with prime statistics and with the resolvents of sums of two and
three roots, and the fact that a neighbouring group fails those checks
(including the pair 9T12, 9T13, which only the 3-sets separate); the descent
certificates and the double-precision screen against full precision; the
radical formulas of both kinds, root by root, with the exact decomposition
re-derived and the affine formula evaluated from its definitions with principal
roots; the group action on the listed roots; non-monic and rescaled inputs,
reducible nonics (including an octic factor with a primitive solvable group),
proofs and the API; the generator families (the tabulated primitive ones
against the JavaScript table, the three-division polynomial against numerical
tripling of points); and the nonic database (totals, a sample of every group,
the examples of the rare groups, brute-force counts for coefficients in
{−1, 0, 1}, the builder's shortcut against the solver) with the degree-9 search
and statistics API.

`test_octic.py` (85 tests) covers the table of 50 groups (orders, transitivity,
solvability from the derived series, pairwise non-conjugacy) and the lattice
data; Galois groups of 22 octics known from elsewhere; agreement with prime
statistics and with the resolvents of sums of two, three and four roots, and
the fact that a neighbouring group fails those checks; the descent
certificates; the radical formulas of all three kinds, root by root, with the
exact decompositions re-derived; the group action on the listed roots (the sum
of a generic monomial over the reported permutations is an integer); non-monic
and rescaled inputs, reducible octics, proofs and the API; the eight generator
families, including the tabulated primitive ones; and the octic database
(totals, a sample of every group, the hand-picked examples, brute-force counts
for coefficients in {−1, 0, 1}) with the degree-8 search and statistics API.

`test_septic.py` (58 tests) covers an example of each of the seven transitive
groups of degree 7, validated against factor-degree statistics over primes,
the certificates, the group action (including the Fano plane), reducible
septics, proofs and the API, and the radical formulas: every solvable group,
known closed forms, the Dickson family, and rescaled and Tschirnhaus-transformed
septics, each checked root by root. It also covers the septic generator
families, the dihedral table, the septic database (totals, a sample of every
group against prime statistics and the solver, brute-force counts for
coefficients in {−1, 0, 1}) and the degree-7 search and statistics API.

`test_lowdegree.py` (55 tests) covers degrees 1 to 4 (every Galois group, closed
forms, random polynomials against SymPy, proofs, the group action on the
roots), the sextic group action for all 16 groups, and the new API fields. It also runs `test_parser.js` (Node),
which feeds 32 valid and 21 invalid inputs to the polynomial parser.

`test_sextic.py` (45 tests) covers one example of each of the 16 transitive
groups of degree 6 (name, verdict, which block systems exist, roots), random
products of conjugate cubics and of quadratics over cubic fields (including
non-monic and rational coefficients), 150 random sextics against SymPy,
reducible sextics with solvable and unsolvable quintic factors, the proofs,
the six generator families over their parameter ranges, the sextic database
(totals, a sample of every group against SymPy, brute-force counts) and the
API.

`test_app.py` (17 tests) covers the web layer: each result kind, input
validation, time limits and the proof endpoint.

`test_features.py` (33 tests) covers the proofs (Eisenstein claims re-derived,
reduction patterns compared with SymPy's factorisation, the right argument for
each group), root isolation and special-function values, the generator
families over their whole slider ranges, the database (totals, a sample against
SymPy, brute-force counts for small coefficients) and the new endpoints.

`test_quintic.py` (85 tests) covers: classical C5/D5/F20/A5/S5 examples; the
known closed form of x⁵ + 15x + 12, including an exact minimal-polynomial
proof; Dummit's resolvent formula for x⁵ + ax + b; the Spearman–Williams
solvable family [3]; Lehmer's cyclic quintics; affine and Tschirnhaus images
of solvable quintics (dense, non-monic, rational coefficients); 120 random
quintics compared with `sympy.galois_group`; reducible quintics of every
factorisation shape; the forced Tschirnhaus fallback path; and the CLI.

## References

1. D. S. Dummit, "Solving solvable quintics", *Mathematics of Computation*
   57 (1991), no. 195, 387–401.
   <https://www.ams.org/journals/mcom/1991-57-195/S0025-5718-1991-1079014-X>
   Source of the F20 invariant θ, the sextic resolvent criterion and the
   Lagrange-resolvent solution. The author's page
   (<https://site.uvm.edu/ddummit/>) lists errata from April and October 2021
   for the worked examples and a 1992 note by Robin Chapman filling a gap in
   the proof of Theorem 1; this program does not depend on that step (see
   Method, step 2).
2. D. Lazard, "Solving quintics by radicals", in *The Legacy of Niels Henrik
   Abel* (O. A. Laudal, R. Piene, eds.), Springer, 2004.
   <https://doi.org/10.1007/978-3-642-18908-1_6>
   A single explicit formula valid in every characteristic other than 2 and 5.
3. B. K. Spearman and K. S. Williams, "Characterization of solvable quintics
   x⁵ + ax + b", *American Mathematical Monthly* 101 (1994), 986–992.
   Parametrisation used to generate test cases.
4. H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer GTM
   138, 1993, §6.3. Resolvent methods for Galois groups; the basis of SymPy's
   `galois_group` (`sympy.polys.numberfields.galoisgroups`), which is used
   here only as an independent cross-check.

7. R. P. Stauduhar, "The determination of Galois groups", *Mathematics of
   Computation* 27 (1973), 981–996.
   <https://doi.org/10.1090/S0025-5718-1973-0327712-4>
   The descent through the lattice of transitive groups with resolvents, used
   by `octic.py`, `nonic.py` and `decic.py`.
8. J. H. Conway, A. Hulpke and J. McKay, "On transitive permutation groups",
   *LMS Journal of Computation and Mathematics* 1 (1998), 1–8, and the GAP
   transitive groups library (<https://github.com/hulpke/transgrp>). Source of
   the generators and numbering of the 50 groups of degree 8, the 34 of
   degree 9 and the 45 of degree 10.
9. C. Fieker and J. Klüners, "Computation of Galois groups of rational
   polynomials", *LMS Journal of Computation and Mathematics* 17 (2014).
   <https://arxiv.org/abs/1211.3588>
   Relative resolvents: each step works inside the group already found, which
   keeps the resolvent degrees at 120 or less for octics, 840 for nonics and
   2520 for decics.

11. C. Jordan, "Sur la limite de transitivité des groupes non alternés",
    *Bulletin de la Société Mathématique de France* 1 (1873), 40–71; see
    H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Theorem
    13.9. A primitive group of degree n containing a cycle of prime length at
    most n − 3 contains Aₙ.
12. É. Galois, "Mémoire sur les conditions de résolubilité des équations par
    radicaux" (1831, published 1846); see D. A. Cox, *Galois Theory*, 2nd ed.,
    Wiley, 2012, chapter 14. Solvable transitive groups of prime degree lie in
    AGL(1, p); primitive solvable groups have prime-power degree and are
    affine.
13. W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge
    University Press, 1911. A transitive group of prime degree is solvable or
    doubly transitive.
14. D. Kozen and S. Landau, "Polynomial decomposition algorithms", *Journal of
    Symbolic Computation* 7 (1989), 445–456. Functional decomposition from the
    leading coefficients.
15. I. Schur, "Gleichungen ohne Affekt", *Sitzungsberichte der Preussischen
    Akademie der Wissenschaften* (1930), 443–449; E. S. Selmer, "On the
    irreducibility of certain trinomials", *Mathematica Scandinavica* 4
    (1956), 287–302; H. Osada, "The Galois groups of the polynomials
    Xⁿ + aXˡ + b", *Journal of Number Theory* 25 (1987), 230–238. Sources of
    the test families: the truncated exponential series have group Aₙ when 4
    divides n and Sₙ otherwise, and xⁿ − x − 1 is irreducible with group Sₙ.

Recent related work (surveyed in December 2026, not used by the algorithm):

5. E. Shaska, "Zgjidhja e ekuacionit të gradës së 5-të" (in Albanian),
   arXiv:2501.01440, December 2024. Necessary and sufficient conditions for
   solvability of the quintic in terms of its invariants.
6. E. Shaska and T. Shaska, "Galois groups of polynomials and neurosymbolic
   networks", arXiv:2501.12978, January 2025. Machine-learning classification
   of Galois groups aimed at deciding solvability by radicals; a heuristic
   classifier, whereas the resolvent test above is exact.

10. A. Altmann, C. Awtrey, S. Cryan, K. Shannon and M. Touchette, "Galois
    groups of doubly even octic polynomials", *Journal of Algebra and Its
    Applications* 19 (2020), no. 1; and Chen, Chin and Tan, "Galois groups of
    certain even octic polynomials",
    arXiv:2210.10257 (2022). Elementary classifications of the Galois group of
    x⁸ + ax⁴ + b and of palindromic even octics; here these are simply members
    of the "quadratic in x⁴" and "palindromic" families.

A literature search for 2022–2026 work turned up nothing that supersedes
[1]–[2] for the exact decision-and-solve problem; newer papers on "solving the
quintic" mostly concern iteration (Doyle–McMullen, Crass) or approximate
formulas, which do not produce radical expressions.
