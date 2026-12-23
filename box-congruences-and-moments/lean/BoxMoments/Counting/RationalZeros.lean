module

public import BoxMoments.Counting.Integral

/-!
# Uniformity in rational coefficients

Clearing denominators only on the finite support window leaves both
the rational zero set and the geometric path condition unchanged.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Path

variable {ι R : Type*} {Λ : Finset (ι → ℕ)} {f : Coeff ι ℚ}

def denom (Λ : Finset (ι → ℕ)) (f : Coeff ι ℚ) : ℕ :=
  ∏ e ∈ Λ, (f e).den

def clear (Λ : Finset (ι → ℕ)) (f : Coeff ι ℚ) : Coeff ι ℤ :=
  fun e => ((denom Λ f / (f e).den : ℕ) : ℤ) * (f e).num

theorem denom_pos (Λ : Finset (ι → ℕ)) (f : Coeff ι ℚ) : 0 < denom Λ f :=
  prod_pos fun _ _ => Rat.den_pos _

theorem clear_spec {e : ι → ℕ} (he : e ∈ Λ) :
    (clear Λ f e : ℚ) = (denom Λ f : ℚ) * f e := by
  have hd : (f e).den ∣ denom Λ f := dvd_prod_of_mem (fun b => (f b).den) he
  rw [clear, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← mul_assoc,
    ← Nat.cast_mul, Nat.div_mul_cancel hd]

variable [Fintype ι] [CommRing R]

theorem value_clear (Λ : Finset (ι → ℕ)) (f : Coeff ι ℚ) (φ : ℚ →+* R) (y : ι → R) :
    integralValue Λ (clear Λ f) y = φ (denom Λ f) * Grid.value Λ f φ y := by
  rw [integralValue, Grid.value, Grid.value, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have heq := congrArg φ (clear_spec (f := f) he)
  rw [map_intCast, map_mul] at heq
  simp only [Int.coe_castRingHom, heq, mul_assoc]

theorem clear_zero (Λ : Finset (ι → ℕ)) (f : Coeff ι ℚ) (φ : ℚ →+* R) (y : ι → R) :
    integralValue Λ (clear Λ f) y = 0 ↔ Grid.value Λ f φ y = 0 := by
  have hu : IsUnit (φ (denom Λ f)) :=
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (denom_pos Λ f).ne')).map φ
  rw [value_clear Λ f φ y]
  exact ⟨fun h => hu.mul_left_cancel (h.trans (mul_zero _).symm),
    fun h => by rw [h, mul_zero]⟩

def RationalRigid (Λ : Finset (ι → ℕ)) (F : List (Coeff ι ℚ)) (K : ℕ) (x : ι → ℤ) :=
  ∀ u : ι → Polynomial (AlgebraicClosure ℚ), (∀ i, (u i).natDegree ≤ K) →
    (∀ i, (u i).eval 0 = (x i : AlgebraicClosure ℚ)) →
    (∀ f ∈ F, Grid.value Λ f (C.comp (algebraMap ℚ (AlgebraicClosure ℚ))) u = 0) →
    ∀ i, (u i).natDegree = 0

variable {F : List (Coeff ι ℚ)} {K : ℕ} {x : ι → ℤ}

theorem clear_geometric : Geometric Λ (F.map (clear Λ)) K x ↔ RationalRigid Λ F K x := by
  constructor
  · intro h u hu h0 hf
    refine h u hu ⟨h0, ?_⟩
    intro g hg
    obtain ⟨f, he, rfl⟩ := List.mem_map.mp hg
    exact (clear_zero _ _ _ _).mpr (hf f he)
  · intro h u hu ht
    refine h u hu ht.1 fun f he => ?_
    exact (clear_zero _ _ _ _).mp (ht.2 _ (List.mem_map_of_mem he))

theorem rational_zeros [DecidableEq ι] {ε A : ℝ} {H : ι → ℕ} {a : ι → ℤ}
    (h : Short Λ K ε A) (hH : ∀ i, 0 < H i) {E : Finset (ι → ℤ)}
    (hs : E ⊆ sites a H)
    (hx : ∀ x ∈ E, ∀ f ∈ F, Grid.value Λ f (RingHom.id ℚ) (fun i => (x i : ℚ)) = 0)
    (hr : ∀ x ∈ E, RationalRigid Λ F K x) : (E.card : ℝ) ≤ A * volume H ^ ε := by
  refine integral h hH hs ?_ (fun x he => clear_geometric.mpr (hr x he))
  intro x he g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  have h0 := (clear_zero Λ f _ _).mpr (hx x he f hf)
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, ← h0]
  exact value_map _ _ (Int.castRingHom ℚ)

end BoxMoments.Path
