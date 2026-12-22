# Modular hyperbolas in translated boxes

**Partial Lean 4 formalization** of *Modular hyperbolas in translated boxes at arbitrary moduli* (22 December 2026 revision).

For integer shifts $a_j$, positive lengths $H_j$, a modulus $q\ge 2$ and a unit $c$ modulo $q$, let $M=\prod_j H_j$. The manuscript asks for the following estimate in dimensions two and three.

$$
\#\{x\in\mathbb Z^n: 1\le x_j\le H_j,\ \prod_j(a_j+x_j)\equiv c\pmod q\}
\ \ll_\varepsilon\ M^\varepsilon(1+M/q).
$$

**The deduction from (V) alone remains open in this project.** The main Lean theorem takes two inputs, [the numerical height inequality](ModularHyperbolas/Height.lean) and [additional geometric hypotheses](ModularHyperbolas/Main.lean). In particular, constructing the incidence models and their height and differential data is a substantial remaining part of the proof.

## Where to start

| Question | Lean result | Scope |
| --- | --- | --- |
| What exact count is bounded? | [`offset_form`](Audit.lean) | Restates the offset formula above, with one constant for both dimensions. Requires both inputs. |
| What happens for local polynomials? | [`local_polynomial_bound`](ModularHyperbolas/Main.lean) | Independent polynomials over each exact prime-power ring. Requires both inputs. |
| How is the endpoint recovered? | [`weighted_of_strict`](ModularHyperbolas/Endpoint.lean) | Proves the full partition and exponent argument given the strict-range estimate. |
| What if one interval wraps around? | [`long_side`](ModularHyperbolas/LongSide.lean) | Proves $qN\le 2M$ whenever some $H_j\ge q$, in every dimension, without a height hypothesis. |
| How are repeated reductions treated? | [`Contact.contact_matrix`](ModularHyperbolas/GaussContact.lean) | Proves the Gauss thresholds, positive-semidefinite bound and row estimate for normalized discs. |
| What is the obstruction in dimension four? | [`Threefold.supremum_ratio`](ModularHyperbolas/Threefold.lean) | Proves the interpolation supremum $1/2$. The geometric threshold $3/4$ still requires numerical divisor inputs. |

The [proof map](PROOF_MAP.md) records the correspondence with the manuscript, changed arguments and unresolved obligations. In [the cube example](ModularHyperbolas/Examples.lean), Lean checks that the twelve representations of $381$ modulo $512$ in $[124,131]^3$ all have the same reduction modulo two. The count is on integer tuples.

## Reproduce

Use [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. The project pins Lean 4.33.0 and [mathlib at db584cd6](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d). From an existing checkout or the extracted archive, start in the directory containing `lakefile.toml`. For a fresh checkout, run the first two commands as well.

```sh
git clone --single-branch --branch modular-hyperbolas-lean https://github.com/pissedmf/optimizationproblems.git
cd optimizationproblems/modular-hyperbolas-lean
lake exe cache get
python3 scripts/verify.py
```

The [verification script](scripts/verify.py) runs the following checks. It also compares the reported axioms against an allowlist and checks the list of replayed modules.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v ModularHyperbolas
```

The [recorded check](VERIFICATION.txt) covers 209 declarations, including the independent statement, and replays all 37 library modules. The library has no `sorry`, custom axioms or `native_decide`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A premise such as `Geometry models d` appears in a theorem's **type**, so it does not appear in the axiom report. Read the types alongside the audit. Lean's bundled checker replays the project over its imports. This is a kernel check, with no claim of independent mathematical review.

## Provenance

Codex generated this development with parallel Lean proof work and automated checks. The supplied anonymous manuscript credits ChatGPT/Codex assistance. The manuscript and its auxiliary programs are not included. The source file `Modular_Hyperbolas_Revised.tex` has SHA-256 `239849103df8cdd4f7c5937c6e72d03e287a3bf01efb3df911d4066e73fb363f`.

The only direct package dependency is mathlib. [OpenAI's family 383](https://github.com/openai/math/blob/main/lean/docs/383.md) and its [bounded-degree theorem](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Vojta/Main.lean) are relevant background. No theorem from that repository is imported here. The [independent verification report](https://math.mit.edu/~drew/vojta/) concerns the OpenAI statements.

The project follows the reporting practice of [separating geometric hypotheses from formal deductions](https://hexagonmath.org/2612.03058v1) and [identifying the checked Lean declarations](https://github.com/wray-lee/oeis-conjectures-lean/blob/a468d97c3f0dd5fdf2b957be62a0f5ea679dc377/Proofs/Check/SobolewskiConj3.lean). See [formalization.yaml](formalization.yaml) for machine-readable scope and provenance.
