module

public import ModularHyperbolas.Comparison
public import ModularHyperbolas.Collision
public import ModularHyperbolas.Minimal
public import ModularHyperbolas.Repetition
public import ModularHyperbolas.Strict
public import ModularHyperbolas.Endpoint

/-!
# Conditional reductions of the counting theorems

`Geometry` explicitly lists the missing geometric inputs in addition to the
numerical height inequality. This file does not construct those models.
In particular, the main implications have more hypotheses than the manuscript.
-/

@[expose] public section

namespace ModularHyperbolas

open Filter

variable {n : ℕ} {models : HeightDatum → Prop} {d : Fin n → ℕ}

/-- Centered data used to formulate the geometric problem without a strict
volume cut. The expected height comparison requires a bound on log M / log q. -/
structure CenteredBox (d : Fin n → ℕ) where
  q : ℕ
  hq : 2 ≤ q
  H : Fin n → ℕ
  hH : ∀ i, 0 < H i
  F : ℕ → MvPolynomial (Fin n) ℤ
  S : Finset (Fin n → ℤ)
  inside : (↑S : Set _) ⊆ box 0 H
  local_at : ∀ x ∈ S, LocalConditions q d F x

/-- The missing geometric construction for a minimal family. The first
alternative models a log pluricanonical section, and the second requires
interpolation and incidence models in the negative case. The hypothesis
uses only M ≤ q, without imposing a power saving or a bound on U. -/
def ModelAlternative (models : HeightDatum → Prop) (G : Support.SupportTheory n)
    (d : Fin n → ℕ) : Prop :=
  ∀ X : ℕ → CenteredBox d, Tendsto (fun i => volume (X i).H) atTop atTop →
    (∀ i, volume (X i).H ≤ (X i).q) →
    Support.MinimalFamily G (fun i => volume (X i).H) (fun i => (X i).S) →
    CollisionFamily models (fun i => volume (X i).H) ∨
      FibrePowers models (fun i => (X i).q) (fun i => weightedVolume d (X i).H)

/-- The unresolved geometric inputs for a given degree vector, separated
from `TruncatedInequality`. These include bounded proper intersections, the
repetition blowup of Section 3 and the model construction for minimal supports. -/
def Geometry (models : HeightDatum → Prop) (d : Fin n → ℕ) : Prop :=
  (∀ γ : ℝ, 0 < γ → γ < 1 / 2 → Support.RepetitionGeometry models n (∑ i, d i) γ) ∧
    ∃ G : Support.SupportTheory n, ModelAlternative models G d

/-- Rule out a power-sized supported sequence by minimizing the dimension
and handling both possible families of fixed models. -/
theorem noLargeSupported_of_models (hV : TruncatedInequality models)
    (hd : ∀ i, 0 < d i) {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1 / 2)
    {G : Support.SupportTheory n} (h : ModelAlternative models G d) :
    NoLargeSupported d γ := by
  intro X hzero hM δ hδ hsize b heq
  obtain ⟨φ, hφ, hmin⟩ := Support.minimal_family G (fun i => (X i).M)
    (fun i => (X i).S) hM hδ hsize heq
  let Y := X ∘ φ
  let Z : ℕ → CenteredBox d := fun i =>
    ⟨(Y i).q, (Y i).hq, (Y i).H, (Y i).hH, (Y i).F, (Y i).S,
      by rw [← hzero (φ i)]; exact (Y i).inside, (Y i).local_at⟩
  have hm : Tendsto (fun i => (Y i).M) atTop atTop := hM.comp hφ.tendsto_atTop
  rcases h Z hm (fun i => (Y i).M_le_q hd hg) hmin with hc | hp
  · exact no_collision_family hV hm hc
  · have hq : Tendsto (fun i => (Y i).q) atTop atTop :=
      tendsto_atTop_mono (fun i => (Y i).M_le_q hd hg) hm
    exact no_fibre_powers hV hg hg' (fun i => le_trans (by decide : 1 ≤ 2) (Y i).hq)
      (fun i => (Y i).one_le_M.trans ((Y i).M_le_U hd)) (fun i => (Y i).cap) hq hp

/-- The strict-range estimate, by repetition, minimal supports, the two
comparisons, and the sequence criterion for a uniform implied constant. -/
theorem strict_of_geometry (hn : 0 < n) (hd : ∀ i, 0 < d i)
    (hV : TruncatedInequality models) (hgeom : Geometry models d) : StrictBound d := by
  obtain ⟨hrep, G, hg⟩ := hgeom
  apply strict_of_noLargeSupported hd
  · intro γ hγ hγ'
    exact Support.uniformSupport_of_cost hn hd hγ hγ'
      (Support.repetitionCost_of_geometry hγ hV (hrep γ hγ hγ'))
  · intro γ hγ hγ'
    exact noLargeSupported_of_models hV hd hγ hγ' hg

/-- Theorem 1.3 with the additional model assumptions, using integral lifts. -/
theorem weighted_of_geometry (hn : n = 2 ∨ n = 3) (hd : ∀ i, 0 < d i)
    (hV : TruncatedInequality models) (hgeom : Geometry models d) : WeightedBound d :=
  weighted_of_strict hd (strict_of_geometry (by omega) hd hV hgeom)

/-- Theorem 1.3 with the additional model assumptions, stated directly with an
independent polynomial over each exact prime-power residue ring. -/
theorem local_polynomial_bound (hn : n = 2 ∨ n = 3) (hd : ∀ i, 0 < d i)
    (hV : TruncatedInequality models) (hgeom : Geometry models d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ),
      (∀ i, 0 < H i) →
      ∀ (G : ∀ p : ℕ, MvPolynomial (Fin n) (ZMod (p ^ q.factorization p)))
        (S : Finset (Fin n → ℤ)), (↑S : Set _) ⊆ box a H →
        (∀ x ∈ S, ResidueConditions q d G x) →
        (S.card : ℝ) ≤ C * (volume H : ℝ) ^ ε * (1 + (weightedVolume d H : ℝ) / q) := by
  obtain ⟨C, hc, h⟩ := weighted_of_geometry hn hd hV hgeom ε hε
  refine ⟨C, hc, ?_⟩
  intro q hq a H hH G S hs hloc
  obtain ⟨F, hf⟩ := lift_local hq G
  exact h q hq a H hH F S hs (fun x hx => (hf d x).mpr (hloc x hx))

/-- Theorem 1.1 with the additional model assumptions. -/
theorem unit_products (hn : n = 2 ∨ n = 3) (hV : TruncatedInequality models)
    (hgeom : Geometry models (fun _ : Fin n => 1)) : UnitBound n :=
  unit_of_weighted (by omega) (weighted_of_geometry hn (fun _ => Nat.one_pos) hV hgeom)

/-- One constant works in both dimensions. All translations and all
factorizations of the modulus occur after that constant is fixed. -/
theorem uniform_unit_products (hV : TruncatedInequality models)
    (hgeom : ∀ n : ℕ, n = 2 ∨ n = 3 → Geometry models (fun _ : Fin n => 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n = 2 ∨ n = 3 →
      ∀ q : ℕ, 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) →
        ∀ c : (ZMod q)ˣ, ((fibre a H c).card : ℝ) ≤
          C * (volume H : ℝ) ^ ε * (1 + (volume H : ℝ) / q) := by
  obtain ⟨C₂, hc₂, h₂⟩ := unit_products (.inl rfl) hV (hgeom 2 (.inl rfl)) ε hε
  obtain ⟨C₃, _, h₃⟩ := unit_products (.inr rfl) hV (hgeom 3 (.inr rfl)) ε hε
  refine ⟨max C₂ C₃, hc₂.trans_le (le_max_left _ _), ?_⟩
  rintro n (rfl | rfl) q hq a H hH c
  · exact (h₂ q hq a H hH c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  · exact (h₃ q hq a H hH c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

end ModularHyperbolas
