module

public import BoxMoments.Pairing.Selection
public import BoxMoments.Arithmetic.Compress

/-!
# The two-list estimate from the restricted profile and the prime case

All moduli are allowed. The moment is normalized, the intervals may be
translated independently, and zero coefficients are allowed.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q r H K : ℕ} [NeZero q] [NeZero r] {c d : ZMod q} {A : ℝ}

theorem BoxBound.pull (hr : r ∣ q) (hc : addOrderOf c ∣ r) (hd : addOrderOf d ∣ r)
    (h : BoxBound (Compress.coeff hr c) (Compress.coeff hr d) H K A) :
    BoxBound c d H K A := by
  intro a b s hs t ht w v
  have ho : ∀ i, addOrderOf (![c,d] i) ∣ r := by simp [Fin.forall_fin_two,hc,hd]
  have hu : ∀ i, ∀ x ∈ ![s,t] i, IsUnit (x : ZMod q) := by
    rw [Fin.forall_fin_two]
    exact ⟨fun _ hx => (mem_units.mp (hs hx)).2,fun _ hy => (mem_units.mp (ht hy)).2⟩
  have he := Compress.mixed_eq hr ho hu ![w,v]
  rw [finite_two,finite_two] at he
  refine le_trans he.le ?_
  exact h _ _ _ (hs.trans (units_project hr a H)) _ (ht.trans (units_project hr b K)) w v

def ShortBoxes : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
    ∀ (c d : ZMod q) (H K : ℕ), Within H K (addOrderOf c) (addOrderOf d) →
    BoxBound c d H K (A * vol₂ H K ^ ε)

theorem short_boxes (h : JointBoxes) : ShortBoxes := by
  intro ε he
  obtain ⟨A,hA,ha⟩ := h _ he
  refine ⟨A,hA,?_⟩
  intro q inst c d H K hw
  let r := Nat.lcm (addOrderOf c) (addOrderOf d)
  have hr : r ∣ q := Nat.lcm_dvd (conductor_dvd _) (conductor_dvd _)
  have : NeZero r := ⟨(Nat.lcm_pos (addOrderOf_pos c) (addOrderOf_pos d)).ne'⟩
  have hc : addOrderOf c ∣ r := Nat.dvd_lcm_left _ _
  have hd : addOrderOf d ∣ r := Nat.dvd_lcm_right _ _
  apply BoxBound.pull hr hc hd
  apply ha
  · rw [Full,Compress.order hr hc,Compress.order hr hd]
  · rwa [Compress.order hr hc,Compress.order hr hd]

/-- Normalized Theorem 10.1 with all remaining inputs explicit. -/
def TwoLists : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
    ∀ (c d : ZMod q) (H K : ℕ), 0 < H → 0 < K →
    BoxBound c d H K (A * vol₂ H K ^ ε * scale₂ H K (addOrderOf c) (addOrderOf d))

theorem two_lists (h : Profiles) (hp : Leading.StrictRanges (fun _ : Fin 2 => 1)) :
    TwoLists := by
  intro ε he
  obtain ⟨A,hA,ha⟩ := short_boxes (joint_boxes (small_moduli (strict_boxes h)) hp) _ he
  refine ⟨9*A, one_le_mul_of_one_le_of_one_le (by norm_num) hA, ?_⟩
  intro q inst c d H K hh hk
  exact all_lengths hh hk (zero_le_one.trans hA) he.le (ha q c d)

end BoxMoments.Pairing
