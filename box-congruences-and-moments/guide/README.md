# Proof guide

37 numbered items · 71 statement checks · 6,628 named declarations · 42,872 references

[Paper](../paper/BoxCongruences.pdf) · [Detailed proof map](../PROOF_MAP.md) · [Download the offline graph](https://github.com/pissedmf/optimizationproblems/raw/refs/heads/modular-hyperbolas-lean/box-congruences-and-moments/guide/ProofGraph.html)

Save the graph and open it in a browser. **Trace to inputs** displays a shortest path to each recorded input reachable from a selected Lean declaration. Exploration works offline. Only the links to GitHub and published sources need a connection.

## Outline

Arrows point from inputs to consequences. This outline groups related steps. The searchable graph separates the reader’s guide from references extracted by Lean.

```mermaid
flowchart TD
  vo["Published truncated inequality"] --> sp["Rational specialization"]
  bg["Resolution, heights and map spaces"] --> g["Data for each geometric model"]
  g --> sp
  c["Curve interpolation and path tests"] --> l["Numerical comparison"]
  g --> l
  d["BDPP and Lehmann–Xiao"] --> l
  l --> m["Models for the diagonal argument"]
  a["Affine families and integral contacts"] --> m
  sp --> h["Conditional counting estimates"]
  m --> h
  h --> u["Short boxes and hyperbolas"]
  h --> w["Partial leading coefficients"]
  w --> y["Prime powers, forests and general conductors"]
  u --> p["Rational and integral patches"]
  sp --> p
  g --> p
  p --> b["Two-list bound"]
  w --> b
  r["Leading ratios"] --> b
  b --> z["Three lists and specified sharp cases"]
  w --> z
  p --> z
  x["Fifth-power obstruction"] -.-> o["Limit of the projection method"]
  classDef input fill:#f3ebfc,stroke:#8562a4,color:#351d49
  classDef model fill:#ffedc4,stroke:#a76409,color:#583306
  classDef block fill:#d9f2ed,stroke:#1c8075,color:#0a403a
  class vo,bg,d input
  class g model
  class r,c,a,x block
```

## How to read the evidence

* **Lean proof** means the indicated mathematical step is checked with its stated local hypotheses. Follow the source link for its precise type.
* **Conditional proof** means Lean proves the deduction from the indicated inputs. A successful kernel replay does not produce those inputs.
* **Published input** links to the literature or to verification of an upstream result. The OpenAI theorem is a parameter in this build.
* **Data to supply** lists the concrete geometric choices and identifications that the Lean proof still takes as data. These are distinct from a new conjecture.
* **Unfinished step** identifies the older manuscript’s geometric alternative. The companion proof bypasses it.
* **Open scope** marks a stronger conclusion which the paper does not claim.

The reader’s arrows describe the mathematical argument, including applications of general lemmas. In the declaration view, a link is a reference in a Lean type, value, or both. The extractor contracts generated helper declarations until it reaches another named source item. This can give cycles for data types and definitions. It omits Mathlib internals, program-generated names without a source anchor, and the separate Challenge template. The graph cannot determine whether a mathematical hypothesis holds or a theorem statement matches the prose.

## Comparing the two translated-box proofs

The earlier manuscript is marked **MH**. Its [original implication](#step-mhold) uses `ModelAlternative`. The [companion proof](#step-companion) obtains the counting conclusions without it. The graph builder traces references through types and bodies in both projects. It checks that the two companion statements from the bounded-degree theorem reach the upstream statement and the resolution and path records, and that they avoid the old geometric alternative. The four Comparator proofs reach none of those inputs. This is a check on the source dependencies. It does not infer a minimal list of mathematical assumptions.

## Numbered results

| Paper | Result | Evidence |
| --- | --- | --- |
| [1.1](../paper/sections/overview.tex#L127) | [1.1 Short boxes](#step-short) | Conditional proof |
| [1.2](../paper/sections/overview.tex#L146) | [1.2 Separate products and hyperbolas](#step-hyperbola) | Conditional proof |
| [1.3](../paper/sections/overview.tex#L179) | [1.3 Partial leading coefficients](#step-leading) | Conditional proof |
| [1.4](../paper/sections/overview.tex#L218) | [1.4 Guide to the sharp cases](#step-guide) | Conditional proof |
| [2.1](../paper/sections/curves.tex#L27) | [2.1 Products of separate factors](#step-monic) | Conditional proof |
| [2.2](../paper/sections/curves.tex#L65) | [2.2 Successive specialization](#step-successive) | Conditional proof |
| [2.3](../paper/sections/curves.tex#L126) | [2.3 A moving specialization](#step-moving) | Lean proof |
| [2.4](../paper/sections/curves.tex#L199) | [2.4 Clustered interpolation](#step-cluster) | Conditional proof |
| [2.5](../paper/sections/curves.tex#L283) | [2.5 Exact identities and jets](#step-jet) | Conditional proof |
| [3.1](../paper/sections/comparison.tex#L65) | [3.1 Simultaneous comparison](#step-comparison) | Conditional proof |
| [4.1](../paper/sections/heights.tex#L68) | [4.1 Integral coordinates](#step-integer) | Conditional proof |
| [4.2](../paper/sections/heights.tex#L79) | [4.2 All prime-power contacts](#step-contact) | Conditional proof |
| [4.3](../paper/sections/heights.tex#L115) | [4.3 Logarithmic discrepancy](#step-discrepancy) | Conditional proof |
| [5.1](../paper/sections/sites.tex#L23) | [5.1 Change of equation](#step-modulus) | Lean proof |
| [5.2](../paper/sections/sites.tex#L102) | [5.2 Tensor evaluation](#step-tensor) | Lean proof |
| [6.1](../paper/sections/applications.tex#L127) | [6.1 Rational phases in a prime field](#step-field) | Conditional proof |
| [7.1](../paper/sections/fourier.tex#L65) | [7.1 One orientation for every subset](#step-orientation) | Lean proof |
| [7.2](../paper/sections/fourier.tex#L100) | [7.2 Rational sums at prime powers](#step-power) | Conditional proof |
| [8.1](../paper/sections/adelic.tex#L21) | [8.1 Arbitrary conductors](#step-conductors) | Conditional proof |
| [8.2](../paper/sections/adelic.tex#L34) | [8.2 Triangular label estimate](#step-labels) | Lean proof |
| [8.3](../paper/sections/adelic.tex#L91) | [8.3 Retained prime-power precision](#step-precision) | Lean proof |
| [8.4](../paper/sections/adelic.tex#L158) | [8.4 Choose compatible widths](#step-allocate) | Lean proof |
| [9.1](../paper/sections/patches.tex#L10) | [9.1 Rational parameters](#step-rational) | Conditional proof |
| [9.2](../paper/sections/patches.tex#L102) | [9.2 Integral polynomial patches](#step-patch) | Conditional proof |
| [9.3](../paper/sections/patches.tex#L166) | [9.3 Rational values on a patch](#step-values) | Conditional proof |
| [10.1](../paper/sections/pairs.tex#L3) | [10.1 Two lists of arbitrary conductors](#step-pair) | Conditional proof |
| [10.2](../paper/sections/pairs.tex#L96) | [10.2 Restricted two-list profiles](#step-profile) | Conditional proof |
| [10.3](../paper/sections/pairs.tex#L123) | [10.3 Leading ratios in all bidegrees](#step-ratio) | Lean proof |
| [10.4](../paper/sections/pairs.tex#L341) | [10.4 Four distinct inputs](#step-four) | Conditional proof |
| [11.1](../paper/sections/triples.tex#L10) | [11.1 Three lists with a volume loss](#step-triple) | Conditional proof |
| [11.2](../paper/sections/triples.tex#L133) | [11.2 Special widths at unit frequencies](#step-widths) | Conditional proof |
| [12.1](../paper/sections/triangle.tex#L3) | [12.1 Triangles with powers three and four](#step-triangle) | Conditional proof |
| [12.2](../paper/sections/triangle.tex#L226) | [12.2 Projection and lift](#step-wide) | Conditional proof |
| [13.1](../paper/sections/limits.tex#L8) | [13.1 Two deeper fifth-power cancellations](#step-fifth) | Conditional proof |
| [13.2](../paper/sections/limits.tex#L72) | [13.2 Long periods at fifth powers](#step-periods) | Lean proof |
| [13.3](../paper/sections/limits.tex#L151) | [13.3 Integral quotient plane](#step-plane) | Lean proof |
| [13.4](../paper/sections/limits.tex#L224) | [13.4 A prescribed direction](#step-direction) | Conditional proof |

## What remains outside Lean

* **[§2 Curve and pole-space data](#step-curvefacts)** — Supply the function field, its discrete places and uniformizers, the principal-divisor formula and the finite-dimensional pole spaces. The interpolation arguments use these general data.
* **[§4 Fixed-pair choices](#step-match)** — Choose a smooth proper pair, normal crossings divisor, big line bundle, counting model and Weil heights. These suffice for the canonical construction. A presentation also accommodates other height representatives and sets of good primes.
* **[§§3–5 Resolution on each graph](#step-scheme)** — One still supplies an actual compactification, a resolution with compatible local equations and metrics, and the numerical spaces. The tuples, degree lists and final inequalities are derived separately.
* **[§3 Pullbacks and Hom charts](#step-curves)** — Supply a reduction of each covering curve, divisor pullbacks and an affine chart of the space of maps, including regular evaluations and the dimension bound. The incidence conditions on that chart are constructed below.
* **[§9 Smooth-centre blowups](#step-affine)** — For an arbitrary nonzero affine ideal supply the resolved ordinary charts, the volume forms, the integral model and its metrics. The arithmetic incidence family and the height bound are outputs.
* **[§6.2 Surface intersection data](#step-surfacedata)** — Identify blowup pullback and intersection on the chosen surface, generation by prime classes, and numerical triviality of principal divisors. This separate example is independent of the counting argument.
* **[MH §§3–10 Original geometric alternative](#step-mhmissing)** — The earlier route still needs repetition blowups, a theory of minimal supports, and a construction yielding either collision models or incidence models with the specified expansions. This is a project-specific gap in that route. The companion proof of the counting bounds avoids it.
* **[Open scope Sharp bounds in all mixed cases](#step-mixed)** — The estimates proved here retain a possible loss outside the explicit sharp regimes. No claim settles every mixture. The period examples limit particular proof methods and do not disprove a sharp inequality.

## Proof sketches

<a id="step-vojta"></a>

### V · Truncated height inequality

**Published input** · Use the bounded-degree theorem from OpenAI’s math repository. The local project reproduces the definitions at a pinned revision and takes the theorem as an explicit hypothesis. The linked report verifies the upstream build.

[`OAI.NumberTheory.Vojta.TruncatedHeightInequality`](../lean/BoxMoments/Vojta/Upstream.lean#L299) · [Source](https://math.mit.edu/~drew/vojta/)

<a id="step-smooth"></a>

### §4 · Resolution and principalization

**Published input** · Resolve a characteristic-zero graph while preserving its smooth open. Principalize the listed nonzero ideals and resolve the pole boundary. See Kollár, Theorems 26 and 27.

[Source](https://arxiv.org/abs/math/0508332)

<a id="step-duality"></a>

### §3 · Movable curves and duality

**Published input** · BDPP identifies the relevant dual cone. Lehmann and Xiao, Corollary 3.13 in the preprint, approximate its elements by rays of irreducible covering curves.

[Source](https://arxiv.org/pdf/1607.05337#page=13)

<a id="step-deform"></a>

### §3 · Families of maps and curve theory

**Published input** · Use spreading out, normalization, Riemann–Roch and the tangent and obstruction estimate for maps of a smooth projective curve. See Debarre, Theorem 1.9, and the Stacks references in the paper.

[Source](https://perso.imj-prg.fr/wp-content/uploads/debarre-pub/NotesGAEL.pdf)

<a id="step-metric"></a>

### §4 · Heights and local generators

**Published input** · Use functorial heights, evaluation of Cartier divisors, comparison of metrizations and good reduction outside finitely many primes. Matsuzawa gives the height framework for closed subschemes.

[Source](https://arxiv.org/abs/2008.08153)

<a id="step-volume"></a>

### §3, alternative · Volume of big divisors

**Published input** · Use continuity of volume, Fujita approximation, Bertini, positivity of mixed nef intersections and the algebraic Morse inequality. See Boucksom, Favre and Jonsson, Theorems 3.1–3.2 and Proposition 3.3, and Lazarsfeld, Positivity I and II.

[Source](https://arxiv.org/abs/math/0608260)

<a id="step-curvefacts"></a>

### §2 · Curve and pole-space data

**Data to supply** · Supply the function field, its discrete places and uniformizers, the principal-divisor formula and the finite-dimensional pole spaces. The interpolation arguments use these general data.

[`Poles.Curve`](../lean/BoxMoments/Poles/Divisor.lean#L21) · [`Poles.Place`](../lean/BoxMoments/Poles/Place.lean#L21) · [`MapSpaces.Uniformizers`](../lean/BoxMoments/MapSpaces/Sampling.lean#L27)

<a id="step-match"></a>

### §4 · Fixed-pair choices

**Data to supply** · Choose a smooth proper pair, normal crossings divisor, big line bundle, counting model and Weil heights. These suffice for the canonical construction. A presentation also accommodates other height representatives and sets of good primes.

Uses [§4 Heights and local generators](#step-metric)

[`Vojta.Choices`](../lean/BoxMoments/Vojta/Canonical.lean#L29) · [`Vojta.Presentation`](../lean/BoxMoments/Vojta/Specialization.lean#L30) · [`Vojta.compatible`](../lean/BoxMoments/Vojta/Specialization.lean#L77)

<a id="step-scheme"></a>

### §§3–5 · Resolution on each graph

**Data to supply** · One still supplies an actual compactification, a resolution with compatible local equations and metrics, and the numerical spaces. The tuples, degree lists and final inequalities are derived separately.

Uses [§4 Resolution and principalization](#step-smooth) · [§4 Heights and local generators](#step-metric) · [§3 Movable curves and duality](#step-duality) · [§4 Fixed-pair choices](#step-match)

[`Relative.Resolution`](../lean/BoxMoments/Relative/Lift.lean#L27) · [`Relative.Polarization`](../lean/BoxMoments/Relative/Polarization.lean#L33) · [`Relative.Blowup`](../lean/BoxMoments/Relative/Diagonal.lean#L53)

<a id="step-curves"></a>

### §3 · Pullbacks and Hom charts

**Data to supply** · Supply a reduction of each covering curve, divisor pullbacks and an affine chart of the space of maps, including regular evaluations and the dimension bound. The incidence conditions on that chart are constructed below.

Uses [§3 Families of maps and curve theory](#step-deform) · [§2 Curve and pole-space data](#step-curvefacts)

[`Pullbacks.Spread`](../lean/BoxMoments/Pullbacks/Spread.lean#L31) · [`MapSpaces.Universal`](../lean/BoxMoments/MapSpaces/Universal.lean#L26) · [`MapSpaces.Cartier`](../lean/BoxMoments/MapSpaces/Cartier.lean#L50) · [`Pullbacks.Leading.Curve`](../lean/BoxMoments/Pullbacks/Leading.lean#L36) · [`Pullbacks.Paths.Curve`](../lean/BoxMoments/Pullbacks/Witness.lean#L41) · [`Pullbacks.Identity.Curve`](../lean/BoxMoments/Pullbacks/Identity.lean#L31)

<a id="step-affine"></a>

### §9 · Smooth-centre blowups

**Data to supply** · For an arbitrary nonzero affine ideal supply the resolved ordinary charts, the volume forms, the integral model and its metrics. The arithmetic incidence family and the height bound are outputs.

Uses [§4 Resolution and principalization](#step-smooth) · [§4 Heights and local generators](#step-metric) · [§4 Fixed-pair choices](#step-match)

[`Birational.SmoothBlowups`](../lean/BoxMoments/Birational/Resolution.lean#L77) · [`Birational.Resolution`](../lean/BoxMoments/Birational/Resolution.lean#L54)

<a id="step-surfacedata"></a>

### §6.2 · Surface intersection data

**Data to supply** · Identify blowup pullback and intersection on the chosen surface, generation by prime classes, and numerical triviality of principal divisors. This separate example is independent of the counting argument.

Uses [§4 Resolution and principalization](#step-smooth)

[`Surface.Boundary.Tower`](../lean/BoxMoments/Surface/Transform.lean#L32) · [`Surface.Boundary.Classes`](../lean/BoxMoments/Surface/Numerical.lean#L27)

<a id="step-reductions"></a>

### §4 · Finitely many boundary primes

**Lean proof** · The closure of the point meets the closed boundary over a closed set missing the generic point. Clear a denominator to get one nonzero integer. All counted primes divide it and their norms are distinct, so the finite sum agrees with the upstream count.

Uses [§4 Fixed-pair choices](#step-match)

[`Audit.canonical_count_check`](../lean/Audit.lean#L1066) · [`Vojta.Choices.vertical`](../lean/BoxMoments/Vojta/Vertical.lean#L55) · [`Vojta.Choices.equation`](../lean/BoxMoments/Vojta/Finite.lean#L33) · [`Vojta.Choices.norm_dvd`](../lean/BoxMoments/Vojta/Finite.lean#L57) · [`Vojta.Choices.finiteReduction`](../lean/BoxMoments/Vojta/Finite.lean#L70)

<a id="step-specialize"></a>

### V → §4 · Degree one over the rationals

**Conditional proof** · Extend the rational point to the bottom field of definition. Its logarithmic discriminant vanishes. Use the exact count, charge each omitted prime at most its logarithm and absorb any bounded changes of heights.

Uses [V Truncated height inequality](#step-vojta) · [§4 Fixed-pair choices](#step-match) · [§4 Finitely many boundary primes](#step-reductions)

[`Audit.canonical_pair_check`](../lean/Audit.lean#L1072) · [`Audit.specialization_check`](../lean/Audit.lean#L982) · [`Vojta.fixed_pairs`](../lean/BoxMoments/Vojta/Specialization.lean#L79) · [`Vojta.count_eq`](../lean/BoxMoments/Vojta/Count.lean#L32) · [`Vojta.discr_zero`](../lean/BoxMoments/Vojta/Field.lean#L60)

<a id="step-witness"></a>

### §2.3 · Integral test for paths

**Lean proof** · Eliminate the path coefficients after forcing one slot nonzero. Specialization and normalization give the converse over algebraically closed fields. This is the first independent challenge.

[`BoxCongruences.path_locus`](../lean/Solution.lean#L30) · [`Audit.witness_check`](../lean/Audit.lean#L317)

<a id="step-monic"></a>

### 2.1 · Products of separate factors

**Conditional proof** · Normalize a divergent coordinate by a maximal coefficient. The leading term survives for a monic factor. Freezing a nonzero functional excludes a zero factor in an exact product.

Uses [§2 Curve and pole-space data](#step-curvefacts)

[`Audit.monic_contact_check`](../lean/Audit.lean#L719) · [`Audit.monic_exact_check`](../lean/Audit.lean#L732)

<a id="step-successive"></a>

### 2.2 · Successive specialization

**Conditional proof** · Separate all finite alternatives by successive linear tests. An escaping block removes its poles from the contact budget. A finite cut bounds the local dimension by the square of the number of variables.

Uses [§2 Curve and pole-space data](#step-curvefacts)

[`Audit.successive_check`](../lean/Audit.lean#L696) · [`Poles.Problem.successive`](../lean/BoxMoments/Poles/Conclusion.lean#L61)

<a id="step-moving"></a>

### 2.3 · A moving specialization

**Lean proof** · Allow the coefficients of degrees b through b+c to vary in the first polynomial. The contact persists. A chain of prime ideals gives at least c+1 dimensions and rules out any fixed smaller multiplier.

[`Audit.moving_example_check`](../lean/Audit.lean#L1020) · [`Poles.Example.retained`](../lean/BoxMoments/Poles/Example.lean#L60) · [`Dimension.axes_dimension`](../lean/BoxMoments/Dimension/Axes.lean#L66)

<a id="step-cluster"></a>

### 2.4 · Clustered interpolation

**Conditional proof** · Expand the rational functions at each marked point. Isolate the first surviving scale, apply the integral path certificate and bound the total number of tests, including the support term.

Uses [§2 Curve and pole-space data](#step-curvefacts) · [§2.3 Integral test for paths](#step-witness)

[`Clustered.Site.lemma24`](../lean/BoxMoments/Clustered/Conclusion.lean#L74) · [`Audit.cluster_check`](../lean/Audit.lean#L767)

<a id="step-jet"></a>

### 2.5 · Exact identities and jets

**Conditional proof** · At regular marks detect motion by the first nonzero jet. A surviving jet would give a forbidden path. Summing the jet budgets gives a finite test.

Uses [§2 Curve and pole-space data](#step-curvefacts) · [§2.3 Integral test for paths](#step-witness)

[`Audit.jet_check`](../lean/Audit.lean#L742)

<a id="step-family"></a>

### §5 · Affine family and diagonal

**Lean proof** · Build the fibre powers with a single shared parameter block. Verify the prime diagonal, the nonempty opens, the principalization tests and the path certificate after specialization.

Uses [§2.3 Integral test for paths](#step-witness)

[`Audit.affine_family_check`](../lean/Audit.lean#L798) · [`Audit.diagonal_center_check`](../lean/Audit.lean#L948) · [`Audit.affine_ideals_check`](../lean/Audit.lean#L959) · [`Audit.generator_check`](../lean/Audit.lean#L972) · [`Audit.rigidity_check`](../lean/Audit.lean#L820)

<a id="step-maps"></a>

### §3 · Constrained families of maps

**Conditional proof** · After Frobenius, fix shared functions by evaluation. Impose boundary and common contact conditions once, recover each site by interpolation and count the remaining dimensions.

Uses [§3 Pullbacks and Hom charts](#step-curves) · [2.2 Successive specialization](#step-successive) · [2.4 Clustered interpolation](#step-cluster) · [2.5 Exact identities and jets](#step-jet)

[`Audit.partial_maps_check`](../lean/Audit.lean#L861) · [`Audit.cluster_maps_check`](../lean/Audit.lean#L869) · [`Audit.exact_maps_check`](../lean/Audit.lean#L877)

<a id="step-lists"></a>

### §3 · Degrees and residual divisors

**Conditional proof** · The principalized sum of ideals restricts to a true minimum of orders. This gives the positive residual part. Compute the three lists of numerical degrees on the original curve.

Uses [§§3–5 Resolution on each graph](#step-scheme) · [§3 Pullbacks and Hom charts](#step-curves) · [§5 Affine family and diagonal](#step-family)

[`Audit.residual_check`](../lean/Audit.lean#L887) · [`Audit.path_list_check`](../lean/Audit.lean#L896) · [`Pullbacks.Leading.comparison`](../lean/BoxMoments/Pullbacks/Comparison.lean#L32) · [`Pullbacks.Identity.comparison`](../lean/BoxMoments/Pullbacks/Comparison.lean#L40)

<a id="step-comparison"></a>

### 3.1 · Simultaneous comparison

**Conditional proof** · A negative list would force too much deformation. Separate the convex hull from the effective cone and approximate the separating functional by a single covering curve to get a contradiction.

Uses [§3 Constrained families of maps](#step-maps) · [§3 Degrees and residual divisors](#step-lists) · [§3 Movable curves and duality](#step-duality)

[`Audit.partial_comparison_check`](../lean/Audit.lean#L709) · [`Audit.clustered_comparison_check`](../lean/Audit.lean#L781) · [`Audit.exact_comparison_check`](../lean/Audit.lean#L755) · [`Geometry.Numerical.comparison`](../lean/BoxMoments/Geometry/Cone.lean#L60)

<a id="step-direct"></a>

### §3, alternative · Comparison by volume

**Conditional proof** · Translate the hull to just above the big threshold and maximize volume. Uniform mixed-intersection bounds make one sufficiently close ample approximant work for every endpoint. This alternative is independent of the main route.

Uses [§3, alternative Volume of big divisors](#step-volume)

[`Audit.volume_check`](../lean/Audit.lean#L1027) · [`Positivity.Data.comparison`](../lean/BoxMoments/Positivity/Comparison.lean#L39) · [`Positivity.Data.separated`](../lean/BoxMoments/Positivity/Separation.lean#L57)

<a id="step-integer"></a>

### 4.1 · Integral coordinates

**Conditional proof** · In spread data a contact outside the finite exceptional set forces a denominator. Integral coordinates exclude it. Sum the logarithms of the remaining primes.

Uses [§4 Heights and local generators](#step-metric)

[`Birational.Spread.integral`](../lean/BoxMoments/Birational/Spread.lean#L36) · [`LocalHeights.Boundary.bound`](../lean/BoxMoments/LocalHeights/Boundary.lean#L56)

<a id="step-contact"></a>

### 4.2 · All prime-power contacts

**Conditional proof** · An integral unit-ideal identity makes one normalized generator a unit. At bad places compactness bounds the maximum ratio. Read the minimum valuation and sum the local costs.

Uses [§4 Heights and local generators](#step-metric)

[`Birational.Integral.maximum`](../lean/BoxMoments/Birational/Generators.lean#L49) · [`Metrics.Frames.local_estimate`](../lean/BoxMoments/Metrics/Contact.lean#L46) · [`Metrics.Frames.contact`](../lean/BoxMoments/Metrics/Contact.lean#L63) · [`LocalHeights.min_order`](../lean/BoxMoments/LocalHeights/Content.lean#L30)

<a id="step-discrepancy"></a>

### 4.3 · Logarithmic discrepancy

**Conditional proof** · Expand the logarithmic determinant. Two replaced rows coincide. In the ordinary blowup chart the remaining exponent is the codimension minus one.

Uses [§4 Resolution and principalization](#step-smooth)

[`Audit.discrepancy_check`](../lean/Audit.lean#L688)

<a id="step-height"></a>

### §§4–5 · From classes to heights

**Conditional proof** · Perturb by an ample class, choose rational coefficients and a section, then sum local inequalities. When applying the result, insert the fixed-pair height bound. Cyclic averaging is available separately.

Uses [3.1 Simultaneous comparison](#step-comparison) · [4.2 All prime-power contacts](#step-contact) · [4.1 Integral coordinates](#step-integer) · [4.3 Logarithmic discrepancy](#step-discrepancy)

[`Audit.section_check`](../lean/Audit.lean#L679) · [`Sections.Model.common`](../lean/BoxMoments/Sections/Height.lean#L75) · [`Sections.Graph.symmetrize`](../lean/BoxMoments/Sections/Symmetry.lean#L75)

<a id="step-modulus"></a>

### 5.1 · Change of equation

**Lean proof** · Preserve the rows in the rational span with a pivot minor. Pick one extra prime and a kernel vector avoiding every remaining row. This bounds the cost of changing the equation.

[`Audit.modulus_check`](../lean/Audit.lean#L277) · [`Modulus.reduce`](../lean/BoxMoments/Modulus/Leading.lean#L41)

<a id="step-tensor"></a>

### 5.2 · Tensor evaluation

**Lean proof** · A nonzero polynomial survives on the retained fibres. Injectivity in each site block and interpolation in each extra coordinate produce a tuple on the required open.

Uses [§5 Affine family and diagonal](#step-family)

[`Support.Stable.tensor`](../lean/BoxMoments/Support/Tensor.lean#L67) · [`Audit.affine_family_check`](../lean/Audit.lean#L798) · [`Audit.rational_lift_check`](../lean/Audit.lean#L807)

<a id="step-models"></a>

### §5 · Assemble arithmetic models

**Conditional proof** · Construct the leading, clustered and identity models from the verified affine opens and the specified geometric data. The choice of shared slope precedes the number of copies.

Uses [5.2 Tensor evaluation](#step-tensor) · [§§4–5 From classes to heights](#step-height) · [§5 Affine family and diagonal](#step-family)

[`Audit.partial_models_check`](../lean/Audit.lean#L831) · [`Audit.path_models_check`](../lean/Audit.lean#L839) · [`Audit.witness_product_check`](../lean/Audit.lean#L845)

<a id="step-short"></a>

### 1.1 · Short boxes

**Conditional proof** · If the endpoint failed, retain a sparse family of counterexamples. The simultaneous comparison and the common diagonal height bound contradict the surviving strict inequality. Tiling gives the general box estimate.

Uses [§5 Assemble arithmetic models](#step-models) · [V → §4 Degree one over the rationals](#step-specialize)

[`Audit.paths_check`](../lean/Audit.lean#L291) · [`Relative.endpoint`](../lean/BoxMoments/Relative/Counting.lean#L47)

<a id="step-hyperbola"></a>

### 1.2 · Separate products and hyperbolas

**Conditional proof** · A nonconstant path cannot keep a unit product of separate nonconstant factors fixed. Apply the short-box bound and optimize the tiling.

Uses [1.1 Short boxes](#step-short)

[`Audit.hyperbola_check`](../lean/Audit.lean#L41) · [`Audit.product_specialization_check`](../lean/Audit.lean#L991) · [`Path.product_rigid`](../lean/BoxMoments/Polynomial/Paths.lean#L98) · [`distinct_products`](../lean/BoxMoments/Counting/Products.lean#L141)

<a id="step-leading"></a>

### 1.3 · Partial leading coefficients

**Conditional proof** · Keep each required coefficient conductor after changing the equation. The leading comparison and the support estimate exclude excessive concentration.

Uses [§5 Assemble arithmetic models](#step-models) · [5.1 Change of equation](#step-modulus) · [V → §4 Degree one over the rationals](#step-specialize)

[`Audit.geometry_check`](../lean/Audit.lean#L261) · [`Relative.leading`](../lean/BoxMoments/Relative/Counting.lean#L39)

<a id="step-zeros"></a>

### §6 · Integral and rational zeros

**Conditional proof** · Clear denominators and choose a sufficiently large prime preserving the tests. Transfer the congruence estimate to integral zeros and extract a path from excess concentration.

Uses [1.1 Short boxes](#step-short)

[`Path.integral`](../lean/BoxMoments/Counting/Integral.lean#L74) · [`Path.rational_zeros`](../lean/BoxMoments/Counting/RationalZeros.lean#L74) · [`Path.path_of_many`](../lean/BoxMoments/Counting/Integral.lean#L83)

<a id="step-field"></a>

### 6.1 · Rational phases in a prime field

**Conditional proof** · Remove the values at infinity. A moving path forces a vanishing subsum. Count reduced fibres, split into minimal zero blocks and apply Cauchy–Schwarz to their weights.

Uses [1.1 Short boxes](#step-short) · [§6 Integral and rational zeros](#step-zeros)

[`Audit.field_check`](../lean/Audit.lean#L113)

<a id="step-surface"></a>

### §6.2 · The blowup example

**Conditional proof** · Use the intersection identities to identify the numerical classes and test the boundary of the effective cone. The moving curve and the contact calculation are checked separately.

Uses [§6.2 Surface intersection data](#step-surfacedata)

[`Audit.surface_divisors_check`](../lean/Audit.lean#L915) · [`Audit.surface_numerical_check`](../lean/Audit.lean#L925) · [`Audit.surface_global_check`](../lean/Audit.lean#L930) · [`Audit.curve_check`](../lean/Audit.lean#L381) · [`Audit.surface_check`](../lean/Audit.lean#L391)

<a id="step-systems"></a>

### §6.1 · Affine pairs and extension fields

**Conditional proof** · An invertible affine change recovers constant inputs. For an extension field, recover the coordinates from all embeddings using a trace-dual basis, then tile the block support.

Uses [1.1 Short boxes](#step-short)

[`AffinePairs.count`](../lean/BoxMoments/Counting/AffinePairs.lean#L127) · [`Blocks.count`](../lean/BoxMoments/Counting/Extensions.lean#L36) · [`Blocks.rigid`](../lean/BoxMoments/Polynomial/Embedding.lean#L48)

<a id="step-means"></a>

### §6.1 · Averages over nonzero targets

**Lean proof** · Sum each fibre over its unique target. For extension fields, count the independent translations for which no factor is zero. For a fixed box in the pair example use coordinates avoiding zero.

[`Audit.averages_check`](../lean/Audit.lean#L1049)

<a id="step-orientation"></a>

### 7.1 · One orientation for every subset

**Lean proof** · Group nearby prime-power orders. A common small multiplier and a bounded partition let one choice of signs keep every nonempty subset away from cancellation.

[`Orientation.simultaneous`](../lean/BoxMoments/Arithmetic/Approximation.lean#L88) · [`Orientation.prime_power`](../lean/BoxMoments/Arithmetic/Orientation.lean#L111)

<a id="step-necessary"></a>

### §7.1 · Lower bounds for all subsets

**Lean proof** · Delete a least occupied residue at each small prime, bound the loss using the factorial and translate by CRT. Orthogonality and Cauchy–Schwarz then force every subset scale on the same intervals.

[`BoxCongruences.subset_lower_bound`](../lean/Solution.lean#L71) · [`Audit.necessity_check`](../lean/Audit.lean#L1003) · [`Sharpness.uniform`](../lean/BoxMoments/Sharpness/Conclusion.lean#L59) · [`Sharpness.prime_power_half`](../lean/BoxMoments/Sharpness/Conclusion.lean#L41)

<a id="step-power"></a>

### 7.2 · Rational sums at prime powers

**Conditional proof** · Orient each piece, clear rational denominators and read the partial leading orders. Apply the tiled estimate on every piece and sum the fixed number of costs.

Uses [1.3 Partial leading coefficients](#step-leading) · [7.1 One orientation for every subset](#step-orientation)

[`rational_prime_power`](../lean/BoxMoments/Moments/PrimePower.lean#L93) · [`Audit.power_check`](../lean/Audit.lean#L21)

<a id="step-repeat"></a>

### §7 · Repeated lists and bilinear sums

**Conditional proof** · Choose a divisor of the modulus and control a repeated interval by the factorial gcd bound. Apply finite Hölder and amplification to obtain the bilinear consequence.

Uses [1.3 Partial leading coefficients](#step-leading)

[`Audit.repeated_check`](../lean/Audit.lean#L55) · [`Audit.bilinear_check`](../lean/Audit.lean#L92) · [`Repeated.all_moduli`](../lean/BoxMoments/Moments/Repeated.lean#L147)

<a id="step-labels"></a>

### 8.2 · Triangular label estimate

**Lean proof** · Expose the input variables in reverse order. Each label is determined by later inputs on the event. A square-root mass inequality converts the labelled fibre count to a norm bound.

[`triangular_mass`](../lean/BoxMoments/Analysis/Triangular.lean#L152) · [`triangular_profile`](../lean/BoxMoments/Analysis/Profile.lean#L81) · [`stratified_energy`](../lean/BoxMoments/Analysis/Profile.lean#L104)

<a id="step-precision"></a>

### 8.3 · Retained prime-power precision

**Lean proof** · Order the increases in cancellation depth. The accumulated records obey a geometric recursion. Equal positive levels improve the fraction retained.

[`Records.retained_tie`](../lean/BoxMoments/Arithmetic/Retained.lean#L158) · [`Records.retained_flat`](../lean/BoxMoments/Arithmetic/Retained.lean#L164) · [`Adelic.read_steps`](../lean/BoxMoments/Adelic/Record.lean#L118) · [`Adelic.keep_precision`](../lean/BoxMoments/Adelic/Retention.lean#L138)

<a id="step-allocate"></a>

### 8.4 · Choose compatible widths

**Lean proof** · Use multiplicative submodularity. The union of tight subsets is tight, and all indices outside that union are saturated. Its ratio attains the required cost.

[`allocate`](../lean/BoxMoments/Combinatorics/Allocation.lean#L186) · [`allocate_lcm`](../lean/BoxMoments/Combinatorics/Scale.lean#L76) · [`scale_divisors`](../lean/BoxMoments/Combinatorics/Scale.lean#L81)

<a id="step-conductors"></a>

### 8.1 · Arbitrary conductors

**Conditional proof** · Align signs on a forest of prime incidences. On remaining primes retain partial precision, select a common polynomial and optimize widths. The general estimate allows a loss.

Uses [1.3 Partial leading coefficients](#step-leading) · [7.1 One orientation for every subset](#step-orientation) · [8.2 Triangular label estimate](#step-labels) · [8.3 Retained prime-power precision](#step-precision) · [8.4 Choose compatible widths](#step-allocate)

[`Audit.adelic_check`](../lean/Audit.lean#L67) · [`Adelic.arbitrary_conductors`](../lean/BoxMoments/Moments/Adelic.lean#L85) · [`Adelic.sharp_on_forest`](../lean/BoxMoments/Moments/Adelic.lean#L128) · [`Adelic.cube_free_full`](../lean/BoxMoments/Adelic/Construction.lean#L177)

<a id="step-incidence"></a>

### §9.1 · Incidence height bound

**Conditional proof** · Choose a smooth minor separately at each prime. Read orders on an ordinary blowup chart, compare the canonical class, and evaluate the resulting estimate on integral tuples.

Uses [V → §4 Degree one over the rationals](#step-specialize) · [§9 Smooth-centre blowups](#step-affine) · [4.2 All prime-power contacts](#step-contact) · [4.1 Integral coordinates](#step-integer) · [4.3 Logarithmic discrepancy](#step-discrepancy)

[`Audit.incidence_model_check`](../lean/Audit.lean#L792) · [`Audit.incidence_check`](../lean/Audit.lean#L334)

<a id="step-rational"></a>

### 9.1 · Rational parameters

**Conditional proof** · Bound parameter heights using incidence. Combine planar path counting and the one-pole test to obtain a common parametrization on many points.

Uses [1.1 Short boxes](#step-short) · [§9.1 Incidence height bound](#step-incidence)

[`Audit.parameters_check`](../lean/Audit.lean#L244) · [`Smooth.rational_parameters`](../lean/BoxMoments/Smooth/Conclusion.lean#L37)

<a id="step-patch"></a>

### 9.2 · Integral polynomial patches

**Conditional proof** · Control the common denominator and a moving leading numerator by interpolation at the real and finite places. Subdivision produces an integral polynomial piece.

Uses [9.1 Rational parameters](#step-rational)

[`Incidence.patches`](../lean/BoxMoments/Incidence/Applications.lean#L33) · [`Audit.local_patch_check`](../lean/Audit.lean#L347)

<a id="step-values"></a>

### 9.3 · Rational values on a patch

**Conditional proof** · Lift the small coefficient relation to characteristic zero. A Wronskian forces constancy, and the preimage argument bounds the number of values.

Uses [9.2 Integral polynomial patches](#step-patch)

[`Audit.values_check`](../lean/Audit.lean#L129) · [`Patch.rational_values`](../lean/BoxMoments/Patches/Values.lean#L48)

<a id="step-ratio"></a>

### 10.3 · Leading ratios in all bidegrees

**Lean proof** · Compare leading coefficients in a p-adic splitting argument. Bounded-degree alternatives control the possible ratios. This target is independent of all geometric data.

[`BoxCongruences.leading_ratio`](../lean/Solution.lean#L50) · [`Audit.ratio_check`](../lean/Audit.lean#L220) · [`Divisors.ratio_classes`](../lean/BoxMoments/Divisors/Padic.lean#L25)

<a id="step-secondratio"></a>

### §10, alternative · Coefficient-ring certificate

**Lean proof** · Work with coefficient functions, track denominator weights and clear a finite filtration identity. This records the algebraic certificate used in the second proof.

[`Audit.identity_check`](../lean/Audit.lean#L363) · [`Rees.identity`](../lean/BoxMoments/Rees/Identity.lean#L38)

<a id="step-profile"></a>

### 10.2 · Restricted two-list profiles

**Conditional proof** · Control the weighted mass of restricted fibres with local ratio classes. Group and recombine. Each surviving refinement grows the modulus enough for a uniform bound on the number of rounds.

Uses [10.3 Leading ratios in all bidegrees](#step-ratio) · [9.3 Rational values on a patch](#step-values)

[`Pairing.profiles_of_round`](../lean/BoxMoments/Pairing/Refinement.lean#L34) · [`Pairing.iteration`](../lean/BoxMoments/Pairing/Iteration.lean#L20) · [`Pairing.matched_bound`](../lean/BoxMoments/Pairing/Rectangle.lean#L79)

<a id="step-pair"></a>

### 10.1 · Two lists of arbitrary conductors

**Conditional proof** · Read a collision in the original and reflected targets. The two gcd profiles control different prime depths. Combine the estimates after compression and tiling.

Uses [10.2 Restricted two-list profiles](#step-profile) · [1.3 Partial leading coefficients](#step-leading) · [7.2 Rational sums at prime powers](#step-power) · [8.4 Choose compatible widths](#step-allocate)

[`Audit.pair_check`](../lean/Audit.lean#L141) · [`Incidence.two_lists`](../lean/BoxMoments/Incidence/Applications.lean#L41)

<a id="step-four"></a>

### 10.4 · Four distinct inputs

**Conditional proof** · Group inputs into two pairs and reflect the second target. Cauchy–Schwarz bounds the sum for each of the three pairings. Take their minimum.

Uses [10.1 Two lists of arbitrary conductors](#step-pair)

[`Audit.four_inputs_check`](../lean/Audit.lean#L1037) · [`Pairing.Input.four_lists`](../lean/BoxMoments/Moments/Four.lean#L67)

<a id="step-secants"></a>

### §§10.5–6 · Sixth-power conflict

**Lean proof** · Eliminate a common target from a three-point test. The divided secants determine two signs per odd prime. A degree bound on the graph of matched classes controls the restricted collision.

[`Audit.sixth_check`](../lean/Audit.lean#L419) · [`Secants.sixth`](../lean/BoxMoments/Secants/Collisions.lean#L54)

<a id="step-small"></a>

### §10.6 · Cubic and quartic moduli

**Conditional proof** · Classify the possible depths. The exceptional cells have at most four points in the restricted fibre. The other cells retain enough precision for the two-variable bound.

Uses [1.3 Partial leading coefficients](#step-leading)

[`Audit.small_check`](../lean/Audit.lean#L451) · [`Secants.two_lists`](../lean/BoxMoments/Secants/Conclusion.lean#L66)

<a id="step-separate"></a>

### §10.7 · Separate coordinate costs

**Conditional proof** · Use integral leading coefficients separately and pay the possible extra factor only on the full-volume term. This route avoids the leading-ratio theorem.

Uses [9.2 Integral polynomial patches](#step-patch) · [1.3 Partial leading coefficients](#step-leading)

[`Audit.separate_check`](../lean/Audit.lean#L400) · [`Separate.two_lists`](../lean/BoxMoments/Separate/Conclusion.lean#L54)

<a id="step-triple"></a>

### 11.1 · Three lists with a volume loss

**Conditional proof** · Compare four sign readings. Bound the local deficits and choose one global reading. Only the full-volume term pays the product of deficits. The tie criteria remove that cost in the stated cases.

Uses [10.1 Two lists of arbitrary conductors](#step-pair) · [1.3 Partial leading coefficients](#step-leading) · [8.3 Retained prime-power precision](#step-precision) · [8.4 Choose compatible widths](#step-allocate)

[`Audit.triple_check`](../lean/Audit.lean#L158) · [`Incidence.three_lists`](../lean/BoxMoments/Incidence/Applications.lean#L47) · [`Triples.sharp`](../lean/BoxMoments/Moments/Three.lean#L59) · [`Triples.sharp_equal`](../lean/BoxMoments/Moments/Three.lean#L91)

<a id="step-widths"></a>

### 11.2 · Special widths at unit frequencies

**Conditional proof** · Derive the required repeated-input estimates in sequence. Apply Cauchy–Schwarz across the cutoffs on the same side of the modulus, allowing equality and permutations.

Uses [10.1 Two lists of arbitrary conductors](#step-pair) · [1.3 Partial leading coefficients](#step-leading) · [§7 Repeated lists and bilinear sums](#step-repeat)

[`Audit.widths_check`](../lean/Audit.lean#L189) · [`Incidence.widths`](../lean/BoxMoments/Incidence/Applications.lean#L53) · [`Widths.Endpoint.permute`](../lean/BoxMoments/Widths/Conclusion.lean#L80)

<a id="step-wide"></a>

### 12.2 · Projection and lift

**Conditional proof** · Find a period with a zero coordinate. Project to two dimensions, use a polynomial patch and recover the third coordinate, or retain a large fixed-coordinate subset.

Uses [9.2 Integral polynomial patches](#step-patch)

[`Audit.wide_check`](../lean/Audit.lean#L471) · [`Periods.wide`](../lean/BoxMoments/Periods/Wide.lean#L27)

<a id="step-classes"></a>

### §§12–13 · Profiles on three edges

**Conditional proof** · Translate each residue class, divide the equations by the common depth and count each reduced fibre. Return from the reduced systems to the original frequencies.

Uses [12.2 Projection and lift](#step-wide) · [9.2 Integral polynomial patches](#step-patch)

[`Audit.reduced_check`](../lean/Audit.lean#L498) · [`Audit.classes_check`](../lean/Audit.lean#L526) · [`Reductions.Grid.Regime.profile`](../lean/BoxMoments/Reductions/Profiles.lean#L28)

<a id="step-triangle"></a>

### 12.1 · Triangles with powers three and four

**Conditional proof** · Resolve compatible sign choices directly. For a conflict, refine the residue classes and use the reduced triangle estimates. Recombine with the weighted norm bounds.

Uses [§§12–13 Profiles on three edges](#step-classes) · [10.1 Two lists of arbitrary conductors](#step-pair) · [1.3 Partial leading coefficients](#step-leading)

[`Audit.triangle_check`](../lean/Audit.lean#L544) · [`TriangleMoment.triangle`](../lean/BoxMoments/TriangleMoment/Sharp.lean#L73)

<a id="step-fifth"></a>

### 13.1 · Two deeper fifth-power cancellations

**Conditional proof** · Select a reading at the smaller of two deeper cancellations. Charge the refined classes on the strict tile. This bounds the specified contribution only.

Uses [§§12–13 Profiles on three edges](#step-classes) · [10.1 Two lists of arbitrary conductors](#step-pair)

[`Audit.fifth_check`](../lean/Audit.lean#L574) · [`TriangleMoment.deeper`](../lean/BoxMoments/TriangleMoment/Sharp.lean#L80)

<a id="step-periods"></a>

### 13.2 · Long periods at fifth powers

**Lean proof** · Construct three conflicting signed readings by CRT. Exclude short periods simultaneously by counting forbidden residues. The obstruction limits this projection method and says nothing about excess collisions.

[`BoxCongruences.long_periods`](../lean/Solution.lean#L122) · [`Audit.obstruction_check`](../lean/Audit.lean#L596) · [`Obstruction.family`](../lean/BoxMoments/Obstruction/Conclusion.lean#L69)

<a id="step-plane"></a>

### 13.3 · Integral quotient plane

**Lean proof** · Choose a shortest period, extract its primitive direction and construct integral quotient coordinates. Control their widths, the fibre and the modulus of the projected system.

[`Audit.projection_check`](../lean/Audit.lean#L617) · [`Projection.System.reduce`](../lean/BoxMoments/Projection/Bound.lean#L30)

<a id="step-fourth"></a>

### §13.2 · A fourth sign reading

**Conditional proof** · For fifth powers, use the fourth sign reading and the quotient area estimate. Extract a projected patch or a one-dimensional concentration under the specified margins.

Uses [13.3 Integral quotient plane](#step-plane) · [9.2 Integral polynomial patches](#step-patch)

[`Audit.fourth_check`](../lean/Audit.lean#L633) · [`Projection.fourth_projection`](../lean/BoxMoments/Projection/Conclusion.lean#L73)

<a id="step-direction"></a>

### 13.4 · A prescribed direction

**Conditional proof** · Fix any period meeting the width condition. Retain either an affine line in the original variables or distinct preimages of a projected polynomial piece. A polynomial lift is not asserted.

Uses [13.3 Integral quotient plane](#step-plane) · [9.2 Integral polynomial patches](#step-patch)

[`Audit.ray_check`](../lean/Audit.lean#L648) · [`Lines.projection`](../lean/BoxMoments/Lines/Conclusion.lean#L53)

<a id="step-cubes"></a>

### §13.3 · Four prime cubes

**Lean proof** · Assign a prime to each sign reading and choose local residues by CRT. Each reading loses an arbitrarily large factor in the selection rule.

[`Audit.cubes_check`](../lean/Audit.lean#L668) · [`FourCubes.limitation`](../lean/BoxMoments/FourCubes/Conclusion.lean#L22)

<a id="step-guide"></a>

### 1.4 · Guide to the sharp cases

**Conditional proof** · Collect the separately checked theorems for prime powers, forests, repeated lists, two lists, and the specified families of triples. This summary is composed of several declarations.

Uses [7.2 Rational sums at prime powers](#step-power) · [§7 Repeated lists and bilinear sums](#step-repeat) · [8.1 Arbitrary conductors](#step-conductors) · [10.1 Two lists of arbitrary conductors](#step-pair) · [11.1 Three lists with a volume loss](#step-triple) · [11.2 Special widths at unit frequencies](#step-widths) · [12.1 Triangles with powers three and four](#step-triangle)

[`Audit.power_check`](../lean/Audit.lean#L21) · [`Audit.repeated_check`](../lean/Audit.lean#L55) · [`Audit.adelic_check`](../lean/Audit.lean#L67) · [`Audit.pair_check`](../lean/Audit.lean#L141) · [`Audit.triple_check`](../lean/Audit.lean#L158) · [`Audit.widths_check`](../lean/Audit.lean#L189) · [`Audit.triangle_check`](../lean/Audit.lean#L544)

<a id="step-mhendpoint"></a>

### MH §§1–2 · Recover the weighted estimate

**Lean proof** · Lift the prime-power polynomials, check the gradient and path conditions for unit products, and subdivide the box to pass from a strict exponent to the endpoint. A side at least q also admits a direct packing bound.

[`ModularHyperbolas.lift_local`](../../modular-hyperbolas-lean/ModularHyperbolas/Local.lean#L65) · [`ModularHyperbolas.unitEquation_smooth`](../../modular-hyperbolas-lean/ModularHyperbolas/Local.lean#L132) · [`ModularHyperbolas.unitEquation_noCurve`](../../modular-hyperbolas-lean/ModularHyperbolas/Local.lean#L142) · [`ModularHyperbolas.partition_bound`](../../modular-hyperbolas-lean/ModularHyperbolas/Partition.lean#L142) · [`ModularHyperbolas.weighted_of_strict`](../../modular-hyperbolas-lean/ModularHyperbolas/Endpoint.lean#L49) · [`ModularHyperbolas.unit_of_weighted`](../../modular-hyperbolas-lean/ModularHyperbolas/Endpoint.lean#L105) · [`ModularHyperbolas.long_side`](../../modular-hyperbolas-lean/ModularHyperbolas/LongSide.lean#L108)

<a id="step-mhcontact"></a>

### MH §8 · Contacts and fixed sites

**Lean proof** · Capped common depths give a positive semidefinite contact matrix. A sparse set of fixed sites controls rows with large contact. These finite estimates allow repeated reductions.

[`ModularHyperbolas.Contact.contact_psd`](../../modular-hyperbolas-lean/ModularHyperbolas/Contact.lean#L218) · [`ModularHyperbolas.Contact.contact_matrix`](../../modular-hyperbolas-lean/ModularHyperbolas/GaussContact.lean#L365) · [`ModularHyperbolas.Anchors.choosing_fixed_sites`](../../modular-hyperbolas-lean/ModularHyperbolas/Anchors.lean#L146) · [`ModularHyperbolas.Anchors.eventually_gap`](../../modular-hyperbolas-lean/ModularHyperbolas/LargeR.lean#L54)

<a id="step-mhorder"></a>

### MH §§9–10 · Using differential expansions

**Conditional proof** · Given the local charts, rank bounds and expansions, factor the diagonal minors, apply the contact bounds to each term, and pass to a divisor inequality. The geometric construction of the expansions is separate.

Uses [MH §8 Contacts and fixed sites](#step-mhcontact)

[`ModularHyperbolas.Discs.disc_inputs`](../../modular-hyperbolas-lean/ModularHyperbolas/Discs.lean#L310) · [`ModularHyperbolas.Diagonals.diagonal_divisibility`](../../modular-hyperbolas-lean/ModularHyperbolas/Diagonals.lean#L211) · [`ModularHyperbolas.Order.strictMotion_of_expansions`](../../modular-hyperbolas-lean/ModularHyperbolas/Motion.lean#L131) · [`ModularHyperbolas.Order.divisor_bound_of_strict`](../../modular-hyperbolas-lean/ModularHyperbolas/Order.lean#L223)

<a id="step-mhmissing"></a>

### MH §§3–10 · Original geometric alternative

**Unfinished step** · The earlier route still needs repetition blowups, a theory of minimal supports, and a construction yielding either collision models or incidence models with the specified expansions. This is a project-specific gap in that route. The companion proof of the counting bounds avoids it.

Uses [MH §§9–10 Using differential expansions](#step-mhorder)

[`ModularHyperbolas.Support.RepetitionGeometry`](../../modular-hyperbolas-lean/ModularHyperbolas/Repetition.lean#L153) · [`ModularHyperbolas.Support.SupportTheory`](../../modular-hyperbolas-lean/ModularHyperbolas/Minimal.lean#L30) · [`ModularHyperbolas.ModelAlternative`](../../modular-hyperbolas-lean/ModularHyperbolas/Main.lean#L42) · [`ModularHyperbolas.Geometry`](../../modular-hyperbolas-lean/ModularHyperbolas/Main.lean#L53)

<a id="step-mhold"></a>

### MH §§1–11 · Original translated-box deduction

**Conditional proof** · Assuming the earlier geometric alternative and numerical height inequality, minimize the supporting family and rule out both outcomes. The original bound follows by partition. A separate companion argument gives the same conclusion via the path test.

Uses [MH §§3–10 Original geometric alternative](#step-mhmissing) · [MH §§1–2 Recover the weighted estimate](#step-mhendpoint)

[`offset_form`](../../modular-hyperbolas-lean/Audit.lean#L19) · [`ModularHyperbolas.TruncatedInequality`](../../modular-hyperbolas-lean/ModularHyperbolas/Height.lean#L31) · [`ModularHyperbolas.Support.minimal_family`](../../modular-hyperbolas-lean/ModularHyperbolas/Minimal.lean#L175) · [`ModularHyperbolas.no_collision_family`](../../modular-hyperbolas-lean/ModularHyperbolas/Collision.lean#L266) · [`ModularHyperbolas.no_fibre_powers`](../../modular-hyperbolas-lean/ModularHyperbolas/Comparison.lean#L103) · [`ModularHyperbolas.strict_of_geometry`](../../modular-hyperbolas-lean/ModularHyperbolas/Main.lean#L80) · [`ModularHyperbolas.weighted_of_geometry`](../../modular-hyperbolas-lean/ModularHyperbolas/Main.lean#L91) · [`ModularHyperbolas.local_polynomial_bound`](../../modular-hyperbolas-lean/ModularHyperbolas/Main.lean#L97)

<a id="step-mhfourth"></a>

### MH §12 · Fourth-power covering argument

**Lean proof** · The short-side case fixes a coordinate. In the longer-side range a determinant gives a line or a plane with a quadratic equation and a derivative cover. This result supplies a cover only.

[`ModularHyperbolas.FourthPower.short_side`](../../modular-hyperbolas-lean/ModularHyperbolas/FourthPower.lean#L365) · [`ModularHyperbolas.FourthPower.plane_quadratic`](../../modular-hyperbolas-lean/ModularHyperbolas/FourthPower.lean#L229) · [`ModularHyperbolas.FourthPower.fibre_cover`](../../modular-hyperbolas-lean/ModularHyperbolas/FourthPower.lean#L471)

<a id="step-mhgap"></a>

### MH §13 · Four-variable threshold gap

**Conditional proof** · The degree calculation bounds the old interpolation ratio by one half and attains it. The supplied blowup and class data give threshold three quarters. Their difference limits this argument alone.

Uses [§6.2 The blowup example](#step-surface)

[`ModularHyperbolas.Threefold.Curve.degree_bound`](../../modular-hyperbolas-lean/ModularHyperbolas/Threefold.lean#L184) · [`ModularHyperbolas.Threefold.supremum_ratio`](../../modular-hyperbolas-lean/ModularHyperbolas/Threefold.lean#L248) · [`ModularHyperbolas.Companion.threefold`](../../modular-hyperbolas-lean/Companion.lean#L208) · [`ModularHyperbolas.Companion.gap`](../../modular-hyperbolas-lean/Companion.lean#L246)

<a id="step-mhcube"></a>

### MH example · Twelve tuples with one reduction

**Lean proof** · In the cube from 124 to 131, exactly twelve ordered products are congruent to 381 modulo 512. Lean checks the enumeration and the common reduction modulo two.

[`ModularHyperbolas.Examples.fibre_512`](../../modular-hyperbolas-lean/ModularHyperbolas/Examples.lean#L77) · [`ModularHyperbolas.Examples.count_512`](../../modular-hyperbolas-lean/ModularHyperbolas/Examples.lean#L82) · [`ModularHyperbolas.Examples.reduction_512`](../../modular-hyperbolas-lean/ModularHyperbolas/Examples.lean#L89)

<a id="step-companion"></a>

### Companion · Translated boxes via polynomial paths

**Conditional proof** · The older local condition excludes all nonconstant polynomial paths. Apply the bounded path test to a rectangle and partition the box. The bounded-degree versions use the upstream height proposition and compatible resolution and curve data. They bypass the earlier ModelAlternative step.

Uses [1.1 Short boxes](#step-short) · [MH §§1–2 Recover the weighted estimate](#step-mhendpoint)

[`ModularHyperbolas.Companion.offsets_of_bounded_degree`](../../modular-hyperbolas-lean/Companion.lean#L273) · [`ModularHyperbolas.Companion.local_polynomials_of_bounded_degree`](../../modular-hyperbolas-lean/Companion.lean#L261) · [`ModularHyperbolas.Companion.strict`](../../modular-hyperbolas-lean/Companion.lean#L97) · [`ModularHyperbolas.Companion.weighted`](../../modular-hyperbolas-lean/Companion.lean#L119) · [`ModularHyperbolas.Companion.products`](../../modular-hyperbolas-lean/Companion.lean#L123) · [`ModularHyperbolas.Companion.local_polynomials`](../../modular-hyperbolas-lean/Companion.lean#L128) · [`ModularHyperbolas.Companion.offsets`](../../modular-hyperbolas-lean/Companion.lean#L143)

<a id="step-mixed"></a>

### Open scope · Sharp bounds in all mixed cases

**Open scope** · The estimates proved here retain a possible loss outside the explicit sharp regimes. No claim settles every mixture. The period examples limit particular proof methods and do not disprove a sharp inequality.

Uses [8.1 Arbitrary conductors](#step-conductors) · [11.1 Three lists with a volume loss](#step-triple) · [13.2 Long periods at fifth powers](#step-periods) · [§13.3 Four prime cubes](#step-cubes)

## Regenerating the graph

Keep both project directories side by side. Build both libraries and the Solution target with the pinned toolchain. From the box-congruences-and-moments directory, run

```sh
python3 guide/extract.py
python3 guide/build.py --check
```

The Lean links in the downloaded graph follow the source revision in `paper/BoxCongruences.tex`. When a release changes the proofs, update both source URLs there and the printed short revision on the first page, then regenerate the graph.

To update a proof sketch, edit `guide/nodes.json`. Run `python3 guide/build.py` to regenerate the guide and interactive graph. The check rejects cycles in the reader’s guide, unknown anchors, unlisted numbered results, missing audit entries and stale outputs. The two Audit files share a name, so the standalone audit is compiled under a temporary module name from identical source bytes. The compiled proof index is rebuilt under `lean/.lake`.
