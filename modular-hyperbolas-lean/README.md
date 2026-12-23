# Modular hyperbolas in translated boxes

[Paper and proof guide](../box-congruences-and-moments/guide) · [Geometric inputs](../box-congruences-and-moments/INPUTS.md) · [Two proof routes](PROOF_MAP.md)

**Partial Lean 4 formalization** of *Modular hyperbolas in translated boxes at arbitrary moduli* (22 December 2026 revision).

For integer shifts $a_j$, positive lengths $H_j$, a modulus $q\ge 2$ and a unit $c$ modulo $q$, let $M=\prod_j H_j$. The manuscript asks for the following estimate in dimensions two and three.

$$
\#\{x\in\mathbb Z^n: 1\le x_j\le H_j,\ \prod_j(a_j+x_j)\equiv c\pmod q\}
\ \ll_\varepsilon\ M^\varepsilon(1+M/q).
$$

**Two proofs are available with explicit hypotheses.** The [companion argument](Companion.lean) derives the displayed estimate and the weighted local-polynomial theorem from (V) and the [resolution and curve inputs](../box-congruences-and-moments/PROOF_MAP.md#deriving-the-estimates-on-lifted-tuples-in-5) of the six-manuscript project. It constructs the arithmetic models there and applies the partition theorem here. The versions `offsets_of_bounded_degree` and `local_polynomials_of_bounded_degree` take the OpenAI height theorem and compatible geometric data. The [dependency check](../box-congruences-and-moments/guide#comparing-the-two-translated-box-proofs) confirms that these proofs bypass `ModelAlternative`.

The [original reduction](ModularHyperbolas/Main.lean) remains available on its own. It assumes the numerical height inequality and additional geometric data, including `ModelAlternative`. The differential and incidence constructions for that particular proof remain incomplete. Neither development claims a deduction from (V) alone.

## Where to start

| Question | Lean result | Scope |
| --- | --- | --- |
| What exact count is bounded? | [`Companion.offsets`](Companion.lean) | The offset formula above with one constant for both dimensions. See [`offset_form`](Audit.lean) for the earlier reduction. |
| What happens for local polynomials? | [`Companion.local_polynomials`](Companion.lean) | One polynomial over each exact prime-power ring, for any positive dimension. Uses the original `ResidueConditions`. |
| How is the endpoint recovered? | [`weighted_of_strict`](ModularHyperbolas/Endpoint.lean) | Proves the full partition and exponent argument given the strict-range estimate. |
| What if one interval wraps around? | [`long_side`](ModularHyperbolas/LongSide.lean) | Proves $qN\le 2M$ whenever some $H_j\ge q$, in every dimension, without a height hypothesis. |
| How are repeated reductions treated? | [`Contact.contact_matrix`](ModularHyperbolas/GaussContact.lean) | Proves the Gauss thresholds, positive-semidefinite bound and row estimate for normalized discs. |
| What is the obstruction in dimension four? | [`Companion.threefold` and `gap`](Companion.lean) | Builds the numerical divisor data from the blowup formulas and class assumptions. The threshold $3/4$ exceeds the [interpolation supremum](ModularHyperbolas/Threefold.lean) by $1/4$. |

The [proof map](PROOF_MAP.md) records the correspondence with the manuscript, changed arguments and unresolved obligations. In [the cube example](ModularHyperbolas/Examples.lean), Lean checks that the twelve representations of $381$ modulo $512$ in $[124,131]^3$ all have the same reduction modulo two. The count is on integer tuples.

## Reproduce

Use [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. The project pins Lean 4.37.1 and [Mathlib at 58f6e1ab](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). From an existing checkout or the extracted archive, start in the directory containing `lakefile.toml`. For a fresh checkout, run the first two commands as well.

```sh
git clone --single-branch --branch modular-hyperbolas-lean https://github.com/pissedmf/optimizationproblems.git
cd optimizationproblems/modular-hyperbolas-lean
lake exe cache get
python3 scripts/verify.py
```

To check the [companion proof](Companion.lean), keep both folders from this branch next to each other. Starting in this folder, run

```sh
(cd ../box-congruences-and-moments/lean && lake exe cache get)
python3 scripts/verify_companion.py
```

The [companion verifier](scripts/verify_companion.py) checks that both projects use identical toolchains and dependencies. It builds both libraries, checks 18 companion declarations and their axiom dependencies, and replays the new module. Each project also has its own verifier for replaying its entire library.

The [stand-alone verifier](scripts/verify.py) runs the following checks. It also compares the reported axioms against an allowlist and checks the list of replayed modules.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v ModularHyperbolas
```

The [recorded check](VERIFICATION.txt) covers 209 declarations, including the independent statement, and replays all 37 library modules. The library has no `sorry`, custom axioms or `native_decide`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A premise such as `Geometry models d` appears in a theorem's **type**, so it does not appear in the axiom report. Read the types alongside the audit. Lean's bundled checker replays the project over its imports. This is a kernel check, with no claim of independent mathematical review.

## Provenance

Aditya supplied the source and directed the project. OpenAI Codex generated the Lean proofs and ran the automated checks. The supplied anonymous manuscript credits ChatGPT/Codex assistance. The manuscript and its auxiliary programs are not included. The source file `Modular_Hyperbolas_Revised.tex` has SHA-256 `239849103df8cdd4f7c5937c6e72d03e287a3bf01efb3df911d4066e73fb363f`.

The stand-alone project's only direct dependency is mathlib. The optional companion file imports the neighboring [BoxMoments library](../box-congruences-and-moments/lean). [OpenAI's family 383](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md) and its [bounded-degree theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean) provide the statement used as an explicit premise in the companion proof. The [degree-one specialization](../box-congruences-and-moments/lean/BoxMoments/Vojta/Finite.lean) is checked locally. The [independent verification report](https://math.mit.edu/~drew/vojta/) concerns the OpenAI statements.

The project follows the reporting practice of [separating geometric hypotheses from formal deductions](https://hexagonmath.org/2612.03058v1) and [identifying the checked Lean declarations](https://github.com/wray-lee/oeis-conjectures-lean/blob/a468d97c3f0dd5fdf2b957be62a0f5ea679dc377/Proofs/Check/SobolewskiConj3.lean). See [formalization.yaml](formalization.yaml) for machine-readable scope and provenance.
