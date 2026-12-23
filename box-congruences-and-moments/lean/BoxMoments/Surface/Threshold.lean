module

public import BoxMoments.Surface.Jacobian
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The threshold in boundary coordinates

Use the strict infinity plane and the ten exceptional primes as
coordinates. A hypersurface on the affine hyperplane is principal.
Its closure has boundary coordinates equal to the negatives of the
orders of a defining polynomial. In the generic charts these are
degrees in the inverse parameter. We allow arbitrary nonnegative real
combinations of such vectors and of the individual boundary primes.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Surface.Boundary

abbrev Form := MvPolynomial (Fin 4) ℂ

def restrict (A : Label) : Form →+* Polynomial R :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (chart A)

/-- The negative boundary orders of an affine hypersurface equation. -/
def poles (f : Form) (A : Label) : ℝ := (restrict A f).natDegree

def effective : Set (Label → ℝ) :=
  {v | ∃ (n : ℕ) (F : Fin n → Form) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i A, restrict A (F i) ≠ 0) ∧
    ∀ A, ∑ i, w i * poles (F i) A ≤ v A}

theorem cone (v : Label → ℝ) : v ∈ effective ↔ 0 ≤ v := by
  constructor
  · rintro ⟨n,F,w,hw,_,h⟩ A
    exact le_trans (sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)) (h A)
  · intro hv
    exact ⟨0,fun _ => 1,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun A => by simpa using hv A⟩

theorem closed_cone : closure effective = effective := by
  have he : effective = Set.Ici 0 := Set.ext fun _ => cone _
  rw [he,isClosed_Ici.closure_eq]

/-- Coefficients of K + D + tH in the strict boundary basis. -/
def divisor (t : ℝ) (A : Label) :=
  -(canonicalPole A : ℝ) + 1 + t * (∑ i, ((chart A i).natDegree : ℝ))

theorem coefficient (t : ℝ) (A : Label) :
    divisor t A = -3 + 4*t + (1-t)*A.val.card := by
  have hc : A.val.card ≤ 4 := A.property.trans (by decide)
  rw [divisor,canonical,← Nat.cast_sum,pole_sum,Nat.cast_sub hc]
  norm_num
  ring

/-- In the pullback basis the point coefficient is 2−2t, and the
line coefficient is 1−t. The pullback of infinity has coefficient
one along every boundary component. -/
theorem formula (t : ℝ) (A : Label) :
    divisor t A = -3+4*t + (if A.val.card = 2 then 2-2*t else 0)
      + (if A.val.card = 1 then 1-t else 0) := by
  rw [coefficient]
  have h := A.property
  rcases (show A.val.card = 0 ∨ A.val.card = 1 ∨ A.val.card = 2 by omega) with h|h|h <;>
    norm_num [h]
  ring

theorem threshold (t : ℝ) : divisor t ∈ closure effective ↔ 3/4 ≤ t := by
  rw [closed_cone,cone]
  constructor
  · intro h
    have ht := h infinity
    rw [Pi.zero_apply,coefficient] at ht
    simp only [infinity,card_empty,Nat.cast_zero,mul_zero,add_zero] at ht
    linarith
  · intro h A
    rw [Pi.zero_apply,coefficient]
    have hle : (A.val.card : ℝ) ≤ 2 := by exact_mod_cast A.property
    nlinarith [Nat.cast_nonneg (α := ℝ) A.val.card]

end BoxMoments.Surface.Boundary
