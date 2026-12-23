# Which mathematics is supplied?

[Reader’s guide](guide) · [Paper](paper/BoxCongruences.pdf) · [Detailed deductions](PROOF_MAP.md) · [Statement checks](lean/Audit.lean)

The main estimates are proved as implications. The mathematical text uses general results about smooth varieties, projective curves, and heights. A Lean record is a list of the exact properties used in an implication. A citation supports the underlying mathematics. Producing an inhabitant of each record for the chosen schemes is a separate formalization task.

In the [graph](guide#what-remains-outside-lean), **Data to supply** identifies those records. **Unfinished step** is reserved for the earlier argument that uses `ModelAlternative`. The companion argument avoids it. **Open scope** is the sharp mixed bound beyond the cases proved in the paper.

## The external height theorem

OpenAI’s [statement and definitions](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Statements.lean) and [proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean) are at revision `d8a83e95f2784780115951f4e26343f0de305676`. [Andrew Sutherland’s verification report](https://math.mit.edu/~drew/vojta/) covers the upstream development on Lean 4.34.1. This project runs on Lean 4.37.1.

[Upstream.lean](lean/BoxMoments/Vojta/Upstream.lean) retains the definitions through `TruncatedHeightInequality`. It uses the split Mathlib valuation imports and omits the rest of the upstream file. [verify_upstream.py](lean/scripts/verify_upstream.py) checks the declaration block against its recorded digest. With a path to the original `Statements.lean` as its argument, it compares the block, upstream file digest and expected import change. This is a source check across toolchains. The upstream theorem is passed to the local proofs as an argument.

| Question | Checked here |
| --- | --- |
| How is a rational section viewed as an algebraic point? | [Field of definition](lean/BoxMoments/Vojta/Field.lean) gives the bottom intermediate field, degree one, and the same supporting point. |
| Why is a prime counted only once? | [Prime norms](lean/BoxMoments/Vojta/Prime.lean) are prime and injective in degree one. |
| Is the upstream sum finite? | The [closed image](lean/BoxMoments/Vojta/Vertical.lean) misses the generic point. [Clearing a denominator](lean/BoxMoments/Vojta/Finite.lean) bounds the primes by the divisors of one nonzero integer for each point. |
| What changes when heights or omitted primes change? | The [fixed-pair proof](lean/BoxMoments/Vojta/Specialization.lean) absorbs bounded height changes and the sum of logarithms of the extra omitted primes. |

## Six geometric inputs

### 1. The fixed pair and its metrics · §4

Supply [Choices](lean/BoxMoments/Vojta/Canonical.lean) on a smooth, geometrically integral projective scheme over $\mathbb Q$. Use the reduced pole divisor with normal crossings, a big error bundle, a proper counting model and two Weil heights in the upstream sense. The paper uses an ample error bundle, which is big by the Hilbert polynomial. A simple normal crossings divisor satisfies the local crossing condition even before an étale change of chart.

One may take the height representatives directly from these choices. For an existing pair, [Presentation](lean/BoxMoments/Vojta/Specialization.lean) also allows bounded changes and requires an inclusion of prime contacts outside a fixed exceptional set. On an integral model this inclusion comes from spreading the fixed morphisms and the boundary. Local generators compute the contact order at good places. At the other places use continuity and compactness. See [Matsuzawa, Theorem 4.33](https://arxiv.org/abs/2008.08153) for the local-height rules and [Silverman](https://arxiv.org/abs/math/0407415) for the blowup and gcd interpretation. Identification of the metrics on each chosen model with the specified Weil heights remains a geometric input.

### 2. A curve, its places and local parameters · §2

Use the function field of a smooth projective integral curve over an algebraically closed field. Each closed point defines a discrete valuation with residue field the ground field. Choose a uniformizer there. A principal divisor has finite support and degree zero. These are the properties behind [Place](lean/BoxMoments/Poles/Place.lean), [Curve](lean/BoxMoments/Poles/Divisor.lean) and the local readings used for maps. See the Stacks Project on [algebraic curves](https://stacks.math.columbia.edu/tag/0BRV). The formal proof builds the finite bases, normalizations, Taylor coefficients and [clustered dimension estimate](lean/BoxMoments/Clustered/Conclusion.lean) from such data.

<a id="numerical-classes"></a>

### 3. Resolution, numerical classes and sections · §§3–5

Start from the [prepared affine graph](lean/BoxMoments/Relative/Prepared.lean). Compactify the graph of the rational coordinates and evaluations in a product of projective spaces. Resolve away from the smooth chart to be retained. Principalize the indicated sums of ideals, maintaining normal crossings. On the smooth relative diagonal use the ordinary blowup before resolving the rest of the boundary. These operations use [Kollár, Theorems 26 and 27](https://arxiv.org/abs/math/0508332). A smaller principal open trivializes a projective embedding. Its bounded metric comparison, a spread of the pole coordinates and generators of the exceptional ideal enter [Resolution](lean/BoxMoments/Relative/Lift.lean) and [Blowup](lean/BoxMoments/Relative/Diagonal.lean).

The [numerical data](lean/BoxMoments/Relative/Polarization.lean) include a basis for numerical divisor classes, effective classes, the intersection functionals of individual covering curves, and sections for big rational classes. The main proof uses [Boucksom, Demailly, Păun and Peternell, Theorem 2.2](https://arxiv.org/pdf/math/0405285#page=6) for duality and [Lehmann and Xiao, Corollary 3.15](https://msp.org/ant/2019/13-6/ant-v13-n6-p01-s.pdf#page=23) for density of the individual rays. The latter is [Corollary 3.13 in the preprint](https://arxiv.org/pdf/1607.05337#page=13). The distinction between one curve and a positive sum matters because several strict inequalities must hold on the same curve.

An independent [finite curve test](lean/BoxMoments/Positivity/Comparison.lean) uses [volume and intersection data](lean/BoxMoments/Positivity/Model.lean) instead. Fujita approximation, Bertini and the algebraic Morse inequality supply the general ingredients. See [Boucksom, Favre and Jonsson, Theorems 3.1–3.2 and Proposition 3.3](https://arxiv.org/pdf/math/0608260#page=15) and Lazarsfeld, *Positivity in Algebraic Geometry* I §2.2 and II §11.4. This alternative is checked separately. The main applications use the duality and density route.

### 4. Pullbacks and charts of maps · §3

For each actual covering class choose an integral member meeting the chart, take its normalization and spread the finite list of schemes, maps and divisors to a finitely generated base. Shrink the base before choosing a closed fibre. Preserve smoothness, geometric integrality, degrees and each required nonvanishing condition. The input [Spread](lean/BoxMoments/Pullbacks/Spread.lean) records the individual pullbacks. An invertible sum of ideals on a curve has order the minimum of the generator orders. The [residual degree calculation](lean/BoxMoments/Pullbacks/Residual.lean) uses that property.

The finite residue field fixes the data under a common Frobenius power. For each iterate take an affine neighbourhood of the corresponding map. Shrink it so that finitely many sample evaluations are regular, divisors have constant degree and the generic image lies in the recovery chart. Restricting a Cartier equation to a finite neighbourhood of a mark gives regular coefficients. This supplies the [universal map](lean/BoxMoments/MapSpaces/Universal.lean) and [Cartier equations](lean/BoxMoments/MapSpaces/Cartier.lean). The deformation input is the dimension bound for the *unrestricted* space of maps. Lean builds the equations for the constrained space.

Relevant sources are [Debarre, Theorem 1.9](https://perso.imj-prg.fr/wp-content/uploads/debarre-pub/NotesGAEL.pdf#page=10) and the Stacks Project on [limits](https://stacks.math.columbia.edu/tag/01ZM), [generic flatness](https://stacks.math.columbia.edu/tag/0529), [constructible images](https://stacks.math.columbia.edu/tag/054K), [fibre dimension](https://stacks.math.columbia.edu/tag/05F6), [Euler characteristic](https://stacks.math.columbia.edu/tag/0B9T) and [Riemann–Roch](https://stacks.math.columbia.edu/tag/0B5B).

### 5. Smooth-centre blowups for incidence · §9

[Birational.SmoothBlowups](lean/BoxMoments/Birational/Resolution.lean) quantifies over nonzero ideals given by finite lists of equations. Blow up the ideal. Over the locus where a maximal minor is a unit, the centre is smooth of the stated codimension if nonempty. Retain these ordinary blowup charts while resolving the rest, then spread the coordinates and choose local frames. The [generating sections](lean/BoxMoments/Birational/Generators.lean) encode the integral factorization at good primes and the compact local comparison at the finitely many other primes. See the [smooth-centre blowup formula](https://stacks.math.columbia.edu/tag/0FUT) and the resolution and height sources above. Lean derives the discrepancy and builds the [incidence model](lean/BoxMoments/Incidence/Realization.lean). Applying the height estimate uses the external theorem.

### 6. The separate numerical example · §6.2

The four-variable example uses two stages of blowups. Supply the [pullback, pushforward and fibre intersections](lean/BoxMoments/Surface/Stages.lean) and the [class relations](lean/BoxMoments/Surface/Numerical.lean). Pushing a pulled-back divisor forward gives the original class. Exceptional divisors contract, and the exceptional line bundle has degree $-1$ on a line in a fibre. Prime divisors span the divisor space and principal classes vanish numerically. See [blowing up](https://stacks.math.columbia.edu/tag/01OF), [smooth centres](https://stacks.math.columbia.edu/tag/0FUT) and [Weil divisors](https://stacks.math.columbia.edu/tag/0BE0). Lean derives the [threshold](lean/BoxMoments/Surface/Global.lean) and the [gap with the interpolation bound](../modular-hyperbolas-lean/Companion.lean). This example is independent of the height theorem.

## What no downstream result should silently assume

* The earlier [ModelAlternative](../modular-hyperbolas-lean/ModularHyperbolas/Main.lean) is a project-specific premise of one older derivation. No reference here is offered as a proof of that alternative. The [companion argument](../modular-hyperbolas-lean/Companion.lean) proves the counting conclusions by a different route. [The graph check](guide/build.py) verifies the distinction in the transitive dependencies of both proofs.
* The sharp estimate for **every** mixed conductor pattern is outside the claims. The projection obstruction only describes a limitation of a particular method.
* None of the six groups above is a new Lean axiom. The obligation to exhibit data satisfying the record fields remains visible in the theorem types. The [four comparison results](lean) require none of these records.
