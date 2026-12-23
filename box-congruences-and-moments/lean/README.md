# Four results on box congruences and reciprocal moments

[Read the statements](Challenge.lean) · [Read the proofs](Solution.lean) · [Metadata](formalization.yaml) · [Manuscript](../paper/BoxCongruences.pdf) · [Proof guide](../guide)

This directory contains a Lean library for a larger paper and a small independent comparison of **four results over Mathlib**. The comparison concerns the finite path criterion, leading ratios, a lower bound and a limitation of the projection method. The main upper bounds in the paper have additional geometric hypotheses.

## The statement to inspect

The four public declarations in `BoxCongruences` use Mathlib types throughout. [Challenge.lean](Challenge.lean) imports only Mathlib and has four intentional `sorry` placeholders. [Solution.lean](Solution.lean) imports the four proof developments and supplies the proofs. The two modules are checked separately. The library and the solution have no proof holes. No comparison target assumes a height result.

### 1. [A finite test for polynomial paths](Challenge.lean#L34)

Fix a finite set of monomials and a degree bound. There is one finite list of integral polynomials in the coefficients and the coordinates of a point. Over any algebraically closed field they vanish together exactly when a nonconstant polynomial path of bounded degree passes through the point inside the common zero set. The equations are uniform in the characteristic, even for inseparable substitutions.

The formal statement uses a square coefficient table with as many rows as monomials. Reduction of a larger system to this form is part of the surrounding paper. In the [proof](BoxMoments/Witness/Generators.lean), weights on the nonconstant path coefficients let us choose a chart by normalizing one nonzero coefficient. Elimination gives tests on the base. The criterion in §2 is a tool for recognizing the excluded locus. It gives no point count on its own.

### 2. [Uniform leading ratios](Challenge.lean#L48)

For two polynomials of fixed positive degrees over the p-adic integers, with constant coefficients one, suppose that the nonconstant coefficients have a common divisibility bound and their product has a second such bound. After removing powers of the prime from the leading coefficients, form the ratio with exponents given by the opposite degrees divided by their gcd. At the precision in Lemma 10.3 only boundedly many residues can occur.

The bound and the integer controlling lost precision depend on the two degrees. The set of allowed residues is chosen after the prime and precision, **before** either polynomial or divisibility bound. The [proof](BoxMoments/Divisors/Padic.lean) uses an integral equation in the universal coefficient ring and uniform counting of approximate roots. This order of quantifiers is important when grouping many collisions.

### 3. [One choice of intervals for all subsets](Challenge.lean#L62)

Fix the modulus and interval lengths. Choose the translates first. For every choice of frequencies and every subset of lists, the normalized reciprocal moment with unit indicators is at least the product of all unit counts times the subset volume to the power $1-\varepsilon$, divided by the subset conductor and a constant to the power of the subset size. All lists are nonempty. The constant depends only on $\varepsilon$.

The subgroup carrying the subsum may be much smaller than the whole residue ring. This explains the maximum over subsets in the proposed scale. The [construction](BoxMoments/Sharpness/Conclusion.lean) deletes a least occupied class for each small prime and uses the Chinese remainder theorem. A [factorial estimate](BoxMoments/Sharpness/Factorial.lean) controls the loss in §7.1.

### 4. [Long periods at three fifth powers](Challenge.lean#L80)

Take three distinct primes in $[P,CP]$ for fixed $C\ge 1$ and sufficiently large $P$. Proposition 13.2 constructs a site and coefficients with prescribed orders and cancellation depths. The formal statement gives the three local bilinear laws, their equivalence to the signed reciprocal equations and a translation test on every integer pair. Nonzero periods exist. In each of the three single-sign changes their normalized length, divided by the volume scale in the statement, is at least $P^{1/12}/(4C^{18})$.

The [proof](BoxMoments/Obstruction/Conclusion.lean) uses a finite exclusion argument in place of random slopes. It shows why one projection argument cannot give a general sharp bound. It gives no counterexample to a sharp moment estimate.

## Sources, authorship and scope

These are adaptations from the research manuscripts named in [formalization.yaml](formalization.yaml). The [concordance](../paper/sections/notes.tex) identifies the six drafts underlying the integrated exposition. The supplied drafts carry no named author. Aditya ([@pissedmf](https://github.com/pissedmf)) supplied the material and directed the project. OpenAI Codex wrote and revised the Lean statements and proofs, integrated the manuscript, and ran the automated checks. No claim of priority, independent human review or endorsement by OpenAI is made.

The substantive Lean proofs live in this repository. The full [BoxMoments](BoxMoments) library also contains an adaptation of the [OpenAI bounded-degree statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Statements.lean). It is outside the import closure of these four proofs. For the larger paper, [Audit.lean](Audit.lean) exposes the hypotheses of the geometric deductions. The [remaining inputs](../guide#what-remains-outside-lean) include the concrete realizations of several standard geometric constructions. The license at the [repository root](../../LICENSE) is Apache-2.0.

## Reproduce

Use the pinned Lean 4.37.1 toolchain via elan, Git and Python 3.10 or newer. Run the following from this directory.

```sh
lake exe cache get
lake build Solution
python3 scripts/verify.py
```

The verifier builds the library and solution, checks the upstream declaration block, inspects the expanded statements and all library declarations, and runs Lean’s kernel replay. To compare the four claims with the independent templates, use a separate clean checkout on Linux with Bubblewrap and user namespaces available.

```sh
lake comparator
```

The [configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [local verification record](VERIFICATION.txt) lists the scope of each check. Comparator checks the encoded statements. Assessing their correspondence to the intended mathematics still requires reading them.
