module

public import BoxMoments.MapSpaces.Projection
public import BoxMoments.MapSpaces.Generic
public import BoxMoments.Deformations.ClusterBase

/-!
# A reduced map from a smooth projective curve

Record one coordinate for each shared parameter and each site variable.
The pole divisor of a site coordinate is a fixed linear combination of
the boundary components. It is enough to track these components on
the Hom chart. The common contact divisor will be supplied separately.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.MapSpaces

open Poles Curve Deformations

variable {Z ι : Type*} [Fintype Z] {r : ℕ} {S : Source}

def combine {α : Type*} {s : ℕ} (a : Fin s → ℕ) (D : Fin s → α →₀ ℕ) :=
  ∑ l, a l • D l

theorem combine_scaled {α : Type*} {s : ℕ} (a : Fin s → ℕ)
    (D : Fin s → α →₀ ℕ) (e : ℕ) :
    combine a (fun l => e • D l) = e • combine a D := by
  rw [combine,combine,Finset.smul_sum]
  exact sum_congr rfl (fun i _ => smul_comm _ _ _)

structure Original (S : Source) (Z ι : Type*) (r : ℕ) where
  C : Curve S.k S.F S.α
  T : Uniformizers C
  infinite : Infinite S.α
  dim : ℕ
  genus : ℕ
  canonical : ℤ
  u : ℕ
  boundary : Fin u → S.α →₀ ℕ
  z : Z → S.F
  B : Z → S.α →₀ ℕ
  base : ∀ i, C.bounded (B i) (z i)
  x : Fin r → ι → S.F
  mult : Fin r → ι → Fin u → ℕ
  bounded : ∀ j i, C.bounded (combine (mult j i) boundary) (x j i)

namespace Original

variable (U : Original S Z ι r)

def H (j : Fin r) (i : ι) := combine (U.mult j i) U.boundary

def profile : Profile where
  dim := U.dim
  genus := U.genus
  canonical := U.canonical
  b := Fintype.card Z
  u := U.u
  base i := degree (U.B ((Fintype.equivFin Z).symm i))
  boundary i := degree (U.boundary i)

theorem profile_degree : U.profile.degree =
    U.canonical + (∑ i, (degree (U.boundary i):ℝ)) + 2 * ∑ i, (degree (U.B i):ℝ) := by
  change _ + 2 * (∑ i, (degree (U.B ((Fintype.equivFin Z).symm i)):ℝ)) = _
  rw [Equiv.sum_comp (Fintype.equivFin Z).symm (fun i => (degree (U.B i):ℝ))]
  rfl

def exponent (S : Source) (n : ℕ) := S.p^(S.b*n)

theorem positive (S : Source) (n : ℕ) : 0 < exponent S n := pow_pos S.prime.pos _

omit [Fintype Z] in
theorem powers {D : S.α →₀ ℕ} {f : S.F} (h : U.C.bounded D f) {e : ℕ} (he : 0 < e) :
    U.C.bounded (e • D) (f^e) := by
  intro p
  rw [smul_apply,smul_eq_mul,Nat.cast_mul,← mul_neg,PoleBasis.order_power he]
  exact mul_le_mul_of_nonneg_left (h p) (Int.natCast_nonneg _)

end Original

end BoxMoments.MapSpaces
