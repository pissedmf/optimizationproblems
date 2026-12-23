module

public import BoxMoments.Triangles.Forms

/-!
# Area savings from a compulsory leading divisor
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Periods

open Patch

variable {P Q : ℤ[X]} {s : Finset ℤ} {a : ℤ} {d X Y Z b B k m l r G : ℕ}

theorem moving {M : ℕ} (h : Set.InjOn (fun i => P.eval i) s)
    (hc : M < s.card) (hm : 1 ≤ M) : 0 < P.natDegree := by
  by_contra! he
  have hv (i : ℤ) : P.eval i = P.coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0),eval_C]
  have ht : s.card ≤ 1 := card_le_one.mpr fun i hi j hj => h hi hj ((hv i).trans (hv j).symm)
  omega

theorem lead_pos (hp : 0 < P.natDegree) : 0 < P.leadingCoeff.natAbs :=
  Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr (by intro he; simp [he] at hp))

theorem span_pair (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree)
    (hd : P.natDegree ≤ d) (he : Q.natDegree ≤ d) (hc : d < s.card)
    (hx : Spread s (fun i => P.eval i) X) (hy : Spread s (fun i => Q.eval i) Y)
    (hu : k ∣ P.leadingCoeff.natAbs*Q.leadingCoeff.natAbs) :
    ∃ B : ℕ, 0 < B ∧ Spread s id B ∧ k*B^2 ≤ (3*(d+1))^2*X*Y := by
  have hn := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨B,hB,x,hi,y,hj,rfl⟩ := exact_span hn
  refine ⟨_,Nat.succ_pos _,hB,?_⟩
  have hh := Nat.le_of_dvd (Nat.mul_pos (lead_pos hp) (lead_pos hq)) hu
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [sq,mul_mul_mul_comm]
  apply (Nat.mul_le_mul (hx.leading hp hd hc hi hj) (hy.leading hq he hc hi hj)).trans
  exact le_of_eq (by ring)

theorem scaled_pair {e : Edge m} (h : e.Price k) (hk : k ∣ m) (hl : 0 < l) (hr : 0 < r)
    (h₁ : m.Coprime l) (h₂ : m.Coprime r) (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree)
    {a b : ℤ} (hs : e.Solves (rescale a l P) (rescale b r Q)) :
    k ∣ P.leadingCoeff.natAbs * Q.leadingCoeff.natAbs := by
  have he (a : ℤ) {n : ℕ} (hn : 0 < n) {U : ℤ[X]} (hu : 0 < U.natDegree) :
      0 < (rescale a n U).natDegree ∧
      (rescale a n U).leadingCoeff.natAbs = n*U.leadingCoeff.natAbs := by
    rw [rescale,← (show C a = (a:ℤ[X]) by simp),← C_eq_natCast (R := ℤ)]
    have hc : (n:ℤ) ≠ 0 := by positivity
    rw [natDegree_C_add,natDegree_C_mul hc,leadingCoeff_add_of_degree_lt
      (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by rwa [natDegree_C_mul hc]))),
      leadingCoeff_mul,leadingCoeff_C,Int.natAbs_mul,Int.natAbs_natCast]
    exact ⟨hu,rfl⟩
  obtain ⟨ha,ha'⟩ := he a hl hp
  obtain ⟨hb,hb'⟩ := he b hr hq
  have hv := h ha hb hs
  rw [ha',hb',mul_mul_mul_comm] at hv
  exact ((h₁.mul_right h₂).of_dvd_left hk).dvd_of_dvd_mul_left hv

theorem lift_area (hk : 0 < k) (hz : Z ≤ l*r) (hg : 3*(d+1) ≤ G)
    (hs : k*B^2 ≤ (3*(d+1))^2*X*Y) (hv : X*Y*Z*G^4 ≤ k*l*r) :
    B*Z*G ≤ l*r := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le (l*r))
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    _ = k*B^2*Z^2*G^2 := by ring
    _ ≤ G^2*X*Y*Z^2*G^2 := by
      gcongr ?_ * Z^2 * G^2
      exact hs.trans (by gcongr)
    _ = X*Y*Z*G^4*Z := by ring
    _ ≤ k*l*r*(l*r) := Nat.mul_le_mul hv hz
    _ = _ := by ring

end BoxMoments.Periods
