module

public import BoxMoments.Divisors.Classes
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Coefficientwise approximation over the p-adic integers

Approximating past the leading order preserves the true degree. Extra
digits also recover the unit part at the specified precision.
-/

@[expose] public section

noncomputable section

open BoxMoments.Pairing.Local Polynomial PadicInt Finset

namespace BoxMoments.Divisors

variable {p : ℕ} [hp : Fact p.Prime] {N i k : ℕ} {a : ℤ} {x : ℤ_[p]}

theorem agrees :
    (a : ZMod (p^N)) = toZModPow N x ↔ (p : ℤ_[p])^N ∣ (a:ℤ_[p])-x := by
  rw [← Ideal.mem_span_singleton,← ker_toZModPow,RingHom.mem_ker,map_sub,
    _root_.map_intCast,sub_eq_zero]

theorem int_agrees :
    (p : ℤ)^i ∣ a ↔ (p : ℤ_[p])^i ∣ (a:ℤ_[p]) := by
  rw [← Ideal.mem_span_singleton (α := ℤ_[p]),← ker_toZModPow,RingHom.mem_ker,_root_.map_intCast,
    ← Int.natCast_pow,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem transfer_dvd (h : (a : ZMod (p^N)) = toZModPow N x) (hi : i ≤ N) :
    (p : ℤ)^i ∣ a ↔ (p : ℤ_[p])^i ∣ x := by
  rw [int_agrees]
  have hd := (pow_dvd_pow (p:ℤ_[p]) hi).trans (agrees.mp h)
  exact ⟨fun ha => (dvd_sub_right ha).mp hd,fun hx => (dvd_sub_left hx).mp hd⟩

theorem exact_lift (hx : x ≠ 0) (h : (a : ZMod (p^N)) = toZModPow N x)
    (hn : x.valuation < N) : Exact p x.valuation a := by
  unfold Exact
  rw [transfer_dvd h hn.le,transfer_dvd h hn]
  refine ⟨⟨unitCoeff hx,by rw [mul_comm]; exact unitCoeff_spec hx⟩,?_⟩
  intro hd
  have he : (p:ℤ_[p])^x.valuation * p ∣ (p:ℤ_[p])^x.valuation * ↑(unitCoeff hx) := by
    rw [← pow_succ,mul_comm _ (↑(unitCoeff hx) : ℤ_[p]),← unitCoeff_spec hx]
    exact hd
  have hdiv := (mul_dvd_mul_iff_left (pow_ne_zero _ (irreducible_p (p := p)).ne_zero)).mp he
  exact irreducible_p.not_isUnit (isUnit_of_dvd_unit hdiv (unitCoeff hx).isUnit)

theorem unit_lift (hx : x ≠ 0) (h : (a : ZMod (p^N)) = toZModPow N x)
    (hk : 0 < k) (hn : x.valuation + k ≤ N) :
    (strip p x.valuation a : ZMod (p^k)) = toZModPow k ↑(unitCoeff hx) := by
  have ha := exact_lift hx h (by omega)
  have he : (p:ℤ_[p])^x.valuation * (strip p x.valuation a : ℤ_[p]) = (a:ℤ_[p]) := by
    simpa using congrArg (Int.castRingHom ℤ_[p]) ha.restore
  rw [agrees]
  apply (mul_dvd_mul_iff_left (pow_ne_zero x.valuation (irreducible_p (p := p)).ne_zero)).mp
  rw [← pow_add,mul_sub,he,mul_comm _ (↑(unitCoeff hx) : ℤ_[p]),← unitCoeff_spec hx]
  exact (pow_dvd_pow _ hn).trans (agrees.mp h)

def Approx (N : ℕ) (A : ℤ[X]) (F : ℤ_[p][X]) :=
  A.map (Int.castRingHom (ZMod (p^N))) = F.map (toZModPow N)

theorem Approx.coeff {A : ℤ[X]} {F : ℤ_[p][X]} (h : Approx N A F) (j : ℕ) :
    (A.coeff j : ZMod (p^N)) = toZModPow N (F.coeff j) := by
  simpa only [coeff_map,Int.coe_castRingHom] using
    congrArg (fun P : (ZMod (p^N))[X] => P.coeff j) h

theorem Approx.mul {A B : ℤ[X]} {F G : ℤ_[p][X]} (h : Approx N A F) (h' : Approx N B G) :
    Approx N (A*B) (F*G) := by
  rw [Approx,Polynomial.map_mul,Polynomial.map_mul,h,h']

theorem Approx.high {A : ℤ[X]} {F : ℤ_[p][X]} (h : Approx N A F) (hi : i ≤ N)
    (hf : ∀ j, 0 < j → (p:ℤ_[p])^i ∣ F.coeff j) : High p i A :=
  fun j hj => (transfer_dvd (h.coeff j) hi).mpr (hf j hj)

theorem approximate (F : ℤ_[p][X]) (h0 : F.coeff 0 = 1) (hn : F.leadingCoeff.valuation < N) :
    ∃ A : ℤ[X], Approx N A F ∧ A.coeff 0 = 1 ∧ A.natDegree = F.natDegree ∧
      Exact p F.leadingCoeff.valuation A.leadingCoeff := by
  have : Fact (1 < p^N) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  let c (j : ℕ) := ((toZModPow N (F.coeff j)).val : ℤ)
  let A : ℤ[X] := ∑ j ∈ range (F.natDegree+1), C (c j) * X^j
  have he (j : ℕ) : A.coeff j = c j := by
    simp only [A,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
    split
    · rfl
    · simp [c,coeff_eq_zero_of_natDegree_lt (show F.natDegree < j by omega)]
  have ha : Approx N A F := by
    ext j
    rw [coeff_map,he,coeff_map,Int.coe_castRingHom]
    simp [c]
  have hf : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at h0)
  have hl := exact_lift hf (ha.coeff F.natDegree) hn
  have hd : A.natDegree = F.natDegree := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_)
      (le_natDegree_of_ne_zero hl.ne_zero)
    rw [he]; simp [c,coeff_eq_zero_of_natDegree_lt hj]
  exact ⟨A,ha,by simp only [he,c,h0,map_one,ZMod.val_one,Nat.cast_one],hd,by unfold leadingCoeff; rw [hd]; exact hl⟩

end BoxMoments.Divisors
