module

public import BoxMoments.Secants.Collisions
public import BoxMoments.Secants.Regular

/-!
# Two-list estimate for exponents three and four

This proof uses the two-variable leading estimate directly, without
integral patch extraction or a leading-ratio estimate.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Secants

open Pairing

variable {p r q H K : ℕ} [NeZero q] {c d : ZMod q} {ε C : ℝ}

theorem cells (U : Moduli p r q) (hb : Adelic.EnergyBound 2 2 ε C) (hC : 0 ≤ C)
    (he : 0 < ε) (hc : IsUnit c) (hd : IsUnit d) (hh : 0 < H) (hk : 0 < K) (hv : H*K ≤ q) :
    BoxBound c d H K (3200 * max 4 C * vol₂ H K ^ ε) := by
  let V := vol₂ H K ^ ε
  have hV : 1 ≤ V := Real.one_le_rpow (vol_ge_one hh hk) he.le
  have h0 := zero_le_one.trans hV
  let B := max 4 C * V
  have h4 : 4 ≤ B := (le_max_left (4:ℝ) C).trans
    (le_mul_of_one_le_right (by positivity) hV)
  have hp : 0 ≤ B := by linarith
  have hs : C * V ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) h0
  have hf := full hc hd
  refine BoxBound.mono (A := overhead q * (√B)^2) ?_ ?_
  · intro a b s h1 t h2 w v
    refine colour_split c d w v ?_
    intro t' ht hun
    refine all_cells ?_
    intro i j hj
    have hu : ∀ x ∈ s, IsUnit (x : ZMod q) := fun _ hx => (mem_units.mp (h1 hx)).2
    have h2' := ht.trans h2
    have hw : ∀ y ∈ t', IsUnit (y : ZMod q) := fun _ hy => (mem_units.mp (h2' hy)).2
    have hm := mul_nonneg (mass_nonneg s w) (mass_nonneg t' v)
    rw [Real.sq_sqrt hp]
    by_cases hi : Good q i
    · have h := (regular_estimate U hb hC hc hd hh hk hv hi a b).cell_le hf h1 h2' hu hw hj w v
      rw [Real.sq_sqrt (mul_nonneg hC h0)] at h
      exact h.trans (mul_le_mul_of_nonneg_right hs hm)
    by_cases hg : Good q j
    · have h := (regular_estimate U hb hC hc hd.neg hh hk hv hg a b).flip_le hf h1 h2' hu hw hj w v
      rw [Real.sq_sqrt (mul_nonneg hC h0)] at h
      exact h.trans (mul_le_mul_of_nonneg_right hs hm)
    have hl := classData_of_cell hf hu hw hj
    have h := small U.first U.second U.distinct U.shape hc hd hv
    have hcost := mul_le_mul_of_nonneg_right h4 hm
    rcases U.patterns hl.left hl.right (shared (primitive hf hu hw) hun hj) hi hg with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (h.2 a b s h1 t' h2' w v).trans hcost
    exact (h.1 a b s h1 t' h2' w v).trans hcost
  rw [Real.sq_sqrt hp,mul_assoc]
  exact mul_le_mul_of_nonneg_right U.price hp

theorem two_lists (h : Leading.StrictRanges (fun _ : Fin 2 => 1)) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (p r q : ℕ) [NeZero q], p.Prime → r.Prime → p ≠ r →
      (q = p^3*r^3 ∨ q = p^3*r^4) →
      ∀ (c d : ZMod q) (H K : ℕ), IsUnit c → IsUnit d → 0 < H → 0 < K →
      BoxBound c d H K (A * vol₂ H K ^ ε * scale₂ H K q q) := by
  obtain ⟨C,hC,hb⟩ := Adelic.energy_bound (show (1:ℝ) ≤ 2 by norm_num) h he
  have hc : 1 ≤ 3200 * max 4 C :=
    one_le_mul_of_one_le_of_one_le (by norm_num) ((by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _))
  refine ⟨9*(3200*max 4 C),one_le_mul_of_one_le_of_one_le (by norm_num) hc,?_⟩
  intro p r q inst hp hr hn hq c d H K hu hv hh hk
  have ha : scale₂ H K (addOrderOf c) (addOrderOf d) = scale₂ H K q q := by
    rw [conductor_unit hu,conductor_unit hv]
  rw [← ha]
  apply all_lengths hh hk (zero_le_one.trans hc) he.le
  intro X Y hxy
  have hz := hxy.2.2.2.2
  rw [conductor_unit hu,conductor_unit hv,Nat.lcm_self] at hz
  rcases hq with hq | hq
  · rcases le_total r p with hle | hle
    · exact cells (p := p) (r := r) ⟨hp,hr,hn,Or.inl ⟨hq,hle⟩⟩ hb hC he hu hv hxy.1 hxy.2.1 hz
    exact cells (p := r) (r := p) ⟨hr,hp,hn.symm,Or.inl ⟨hq.trans (Nat.mul_comm _ _),hle⟩⟩
      hb hC he hu hv hxy.1 hxy.2.1 hz
  exact cells (p := p) (r := r) ⟨hp,hr,hn,Or.inr hq⟩ hb hC he hu hv hxy.1 hxy.2.1 hz

end BoxMoments.Secants
