module

public import BoxMoments.Deformations.Conditions

/-!
# The dimension estimate after imposing the fixed conditions

We use the Euler characteristic of the tangent pullback and the local
tangent and obstruction inequality at the amplified map. The height
theorem is applied on that same affine chart. The contact cost f occurs
only once, irrespective of the number of targets.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Deformations

open Dimension

variable {k : Type*} [Field k] {C : Profile} {e f : ℕ}

structure Tangent (A : Chart k C e f) where
  h0 : ℕ
  h1 : ℕ
  riemannRoch : (h0:ℤ) - h1 = -(e:ℤ) * C.canonical + C.dim * (1 - (C.genus:ℤ))
  obstruction : (h0:ℕ∞) ≤ A.family.dimension + h1

namespace Tangent

variable {A : Chart k C e f} (T : Tangent A)

def remaining : ℕ := T.h0 - (T.h1 + A.family.count)

theorem lower :
    -(e:ℝ) * C.degree + C.constant - f ≤ (T.remaining : ℝ) := by
  have he : (T.h0:ℝ) - T.h1 =
      -(e:ℝ) * C.canonical + C.dim * (1 - (C.genus:ℝ)) := by
    exact_mod_cast T.riemannRoch
  have hh : T.h0 ≤ T.remaining + (T.h1 + A.family.count) := by unfold remaining; omega
  have hr := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_add,Nat.cast_add,A.charges] at hr
  unfold Profile.degree Profile.constant
  linarith only [hr,he]

variable {I : Type*} [Fintype I] {σ : I → Type*} [∀ i, Fintype (σ i)]
    {V : ∀ i, Set (σ i → k)} {a : ∀ i, σ i → k} [IsAlgClosed k]

theorem upper (H : Projection A.family V a) : T.remaining ≤ ∑ i, number (V i) (a i) := by
  have hh := T.obstruction.trans (add_le_add_left H.bound _)
  have he : T.h0 ≤ A.family.count + (∑ i, number (V i) (a i)) + T.h1 :=
    ENat.natCast_le_natCast.mp (by simp only [Nat.cast_add]; exact hh)
  unfold remaining
  omega

include T in
theorem estimate (H : Projection A.family V a) :
    -(e:ℝ) * C.degree + C.constant - f ≤ ∑ i, (number (V i) (a i):ℝ) := by
  rw [← Nat.cast_sum]
  exact T.lower.trans (Nat.cast_le.mpr (T.upper H))

end Tangent

end BoxMoments.Deformations
