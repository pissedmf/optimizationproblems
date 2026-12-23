module

public import BoxMoments.EdgeWidths.Uniform

/-!
# Choosing the auxiliary integer from the strict exponent

Ceiling instead of floor avoids a constant in the comparison with
a power of the auxiliary integer. The factor eight includes all three
roundings inside the residue classes.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.TriangleMoment

open Finset Filter Triples Adelic Cycles Conflicts EdgeWidths Patch

variable {γ ε : ℝ} {q G : ℕ} {H : Index → ℕ}

def auxiliary (γ : ℝ) (q : ℕ) := ⌈(q:ℝ)^(γ/100)⌉₊

theorem aux_atTop (hg : 0 < γ) : Tendsto (auxiliary γ) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (show 0 < γ/100 by positivity)).comp tendsto_natCast_atTop_atTop)

theorem power (hg : 0 < γ) :
    ∃ k : ℕ, 0 < k ∧ ∀ q : ℕ, 1 ≤ q → q ≤ auxiliary γ q ^ k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(γ/100))
  have hd : 0 < γ/100 := by positivity
  refine ⟨k,by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk),?_⟩
  intro q hq
  have h₁ := (div_lt_iff₀ hd).mp hk
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  calc
    _ = (q:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (q:ℝ)^(γ/100 * k) := Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hq) (by linarith)
    _ = ((q:ℝ)^(γ/100))^k := Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _

theorem room (hg : 0 < γ) : ∀ᶠ q : ℕ in atTop, 8 * (auxiliary γ q:ℝ)^4 ≤ (q:ℝ)^γ := by
  have ht : Tendsto (fun q : ℕ => (q:ℝ)^(γ/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hg)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 128),eventually_ge_atTop 1] with q hq h
  have h' : (1:ℝ) ≤ q := Nat.one_le_cast.mpr h
  have hp : (0:ℝ) < q := lt_of_lt_of_le zero_lt_one h'
  have hv : (auxiliary γ q:ℝ) ≤ 2 * (q:ℝ)^(γ/100) := by
    have hl := Real.one_le_rpow h' (show 0 ≤ γ/100 by positivity)
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (q:ℝ)^(γ/100))).le.trans (by linarith)
  calc
    _ ≤ 8 * (2 * (q:ℝ)^(γ/100))^4 := by gcongr
    _ = 128 * ((q:ℝ)^(γ/100))^4 := by ring
    _ ≤ (q:ℝ)^(γ/2) * (q:ℝ)^(γ/2) := by
      apply mul_le_mul hq _ (by positivity) (by positivity)
      rw [← Real.rpow_mul_natCast hp.le]
      exact Real.rpow_le_rpow_of_exponent_le h' (by norm_num; linarith)
    _ = _ := by rw [← Real.rpow_add hp,add_halves]

def Margin (H : Index → ℕ) (γ : ℝ) (q : ℕ) := volume H * (q:ℝ)^γ ≤ q

theorem Margin.strict (h : Margin H γ q) (hg : 8 * (G:ℝ)^4 ≤ (q:ℝ)^γ) :
    8 * size H univ * G^4 ≤ q := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,size_cast,← volume]
  refine le_trans ?_ h
  exact (show 8 * volume H * (G:ℝ)^4 = volume H * (8 * (G:ℝ)^4) by ring).le.trans
    (mul_le_mul_of_nonneg_left hg (volume_nonneg _))

end BoxMoments.TriangleMoment
