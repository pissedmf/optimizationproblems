module

public import BoxMoments.Families.Diagonal
public import Mathlib.RingTheory.KrullDimension.Zero

/-!
# Dimension of the small diagonal centre

A varying coordinate excludes dimension zero on the generic fibre. At
a point of its smooth open, take the quotient of the direct sum of the
relative tangent spaces by the diagonal subspace. The shared base and
the coefficient variables give no normal directions.
-/

@[expose] public section

noncomputable section

open MvPolynomial Module

namespace BoxMoments.Families

open Geometry Asymptotic

variable {S : Scale} {ι : Type*} (V : Fibre S ι)

abbrev FibreRing := MvPolynomial ι S.ground ⧸ V.ideal

theorem at_dim_zero {A K : Type*} [CommRing A] [IsDomain A] [Field K] (f : A →+* K)
    (h : ringKrullDim A = 0) (a : A) (ha : f a = 0) : a = 0 := by
  have : Ring.KrullDimLE 0 A := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr h
  have he : (⊥ : Ideal A) = RingHom.ker f :=
    Ideal.isPrime_bot.isMaximal'.eq_of_le (RingHom.ker_ne_top f) bot_le
  rwa [← Ideal.mem_bot,he,RingHom.mem_ker]

theorem positive {d : ℕ} (hd : ringKrullDim (FibreRing V) = d) : 1 ≤ d := by
  by_contra! h
  rw [show d = 0 by omega,Nat.cast_zero] at hd
  have : V.ideal.IsPrime := V.prime
  obtain ⟨x,hx⟩ := exists_site V
  obtain ⟨j,hj⟩ := V.varying
  let f : FibreRing V →+* S.ground := Ideal.Quotient.lift V.ideal (eval x) hx
  apply hj (x j)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply at_dim_zero (A := FibreRing V) f hd
  change eval x (X j - C (x j)) = 0
  rw [_root_.map_sub,eval_X,eval_C,sub_self]

variable (K W : Type*) [Field K] [AddCommGroup W] [Module K W] (r : ℕ)

def constant : W →ₗ[K] (Fin r → W) where
  toFun x := fun _ => x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def differences : (Fin r → W) →ₗ[K] (Fin r × Fin r → W) where
  toFun x ij := x ij.1 - x ij.2
  map_add' x y := by ext; simp; abel
  map_smul' a x := by ext; simp [smul_sub]

theorem tangent (hr : 1 ≤ r) :
    LinearMap.ker (differences K W r) = LinearMap.range (constant K W r) := by
  ext x
  constructor
  · intro hx
    let i : Fin r := ⟨0,hr⟩
    refine ⟨x i,funext fun j => sub_eq_zero.mp ?_⟩
    exact congrFun (LinearMap.mem_ker.mp hx) (i,j)
  rintro ⟨w,rfl⟩
  exact LinearMap.mem_ker.mpr (funext fun _ => sub_self _)

abbrev Normal := (Fin r → W) ⧸ LinearMap.ker (differences K W r)

theorem codimension [FiniteDimensional K W] (hr : 1 ≤ r) :
    finrank K (Normal K W r) = finrank K W * (r-1) := by
  have hi : Function.Injective (constant K W r) := fun _ _ h => congrFun h ⟨0,hr⟩
  have he := (LinearMap.ker (differences K W r)).finrank_quotient_add_finrank
  rw [tangent K W r hr,LinearMap.finrank_range_of_inj hi,finrank_pi_fintype] at he
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at he
  unfold Normal
  rw [tangent K W r hr]
  apply Nat.add_right_cancel (m := finrank K W)
  rw [he,← mul_add_one, Nat.sub_add_cancel hr,mul_comm]

end BoxMoments.Families
