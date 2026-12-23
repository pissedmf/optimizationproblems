module

public import BoxMoments.Widths.Cauchy

/-!
# Two fourth powers

Every three-element subset of the four inputs contains two equal
lengths, also after projection to an arbitrary divisor. The first
interpolation range is therefore sufficient for all proper subsets.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {q : ℕ} {ε A B K : ℝ}

theorem same_self (q : ℕ) (U : ℝ) : SameSide q U U :=
  (le_total U (q:ℝ)).imp (fun h => ⟨h,h⟩) (fun h => ⟨h,h⟩)

theorem three_equal [NeZero q] (ha : 0 ≤ A) (h : RepeatAt 1 ε A)
    (a b c : Input q) (he : a.length = b.length ∨ a.length = c.length ∨ b.length = c.length) :
    three a b c ≤ threeCost a b c ε A := by
  rcases he with e|e|e
  · exact first_range a b c h ha (by rw [e]; exact same_self _ _)
  · have ht := first_range a c b h ha (by rw [e]; exact same_self _ _)
    simpa only [three,threeCost,mul_assoc,mul_left_comm,mul_comm] using ht
  · have ht := first_range b c a h ha (by rw [e]; exact same_self _ _)
    simpa only [three,threeCost,mul_assoc,mul_left_comm,mul_comm] using ht

theorem repeat_length {ι : Type*} {f : ι → Input q} (U V : ℝ)
    (hf : ∀ i, (f i).length = U ∨ (f i).length = V) (i j k : ι) :
    (f i).length = (f j).length ∨ (f i).length = (f k).length ∨
    (f j).length = (f k).length := by
  have h₁ := hf i
  have h₂ := hf j
  have h₃ := hf k
  grind

theorem proper_four (he : 0 ≤ ε) (ha : 1 ≤ A) (hb : 3 ≤ B)
    (h : RepeatAt 1 ε A) (hp : TwoAt ε B) (a b : Input q) :
    Proper ![a,a,b,b.flip] ε (max A B) := by
  intro J hj hne r inst hr
  let f (i : Fin 4) := (![a,a,b,b.flip] i).reduce hr
  have hf (i : Fin 4) : (f i).length = a.length ∨ (f i).length = b.length := by
    fin_cases i <;> simp [f]
  have hc := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ J,hne⟩)
  simp only [card_univ,Fintype.card_fin] at hc
  by_cases hn : J.card ≤ 2
  · exact (small_case he hb hp f J hj hn).trans (bound_mono (le_max_right _ _) f J _)
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp (show J.card = 3 by omega)
  refine le_trans ?_ (bound_mono (le_max_left A B) f _ _)
  have ht := three_equal (zero_le_one.trans ha) h (f i) (f j) (f k)
    (repeat_length _ _ hf i j k)
  have hi : i ∉ ({j,k} : Finset (Fin 4)) := by simp [hij,hik]
  have hy : j ∉ ({k} : Finset (Fin 4)) := by simp [hjk]
  simpa only [moment,bound,widths,squares,prod_insert hi,prod_insert hy,prod_singleton,
    three,average,threeCost,scaleTerm,mul_assoc] using ht

theorem local_four (he : 0 ≤ ε) (h : Leading.Tiled (fun _ : Fin 4 => 1) 2 ε K)
    (hA : 1 ≤ A) (hB : 3 ≤ B) (ha : RepeatAt 1 ε A) (hb : TwoAt ε B) :
    LocalEstimate 2 ε (max K ((max A B)^2)) := by
  intro q inst hq a b
  rw [split_cost]
  have hnn : 0 ≤ count (Fin (2+2)) q * max K ((max A B)^2) :=
    mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans (le_max_right _ _))
  refine covered (z := fun x => a.phase x + a.phase x)
    (fun x hx => double_anchor (a.phase_unit x hx)) (by decide) (by decide) hnn ?_
  intro d s t hs ht h₁ h₂ h₃
  rw [factor_cost,← four_power,← four_cost]
  exact full_bound h hq _ (full_four (a := a.cut s hs) (b := b.cut t ht) h₁ h₂ h₃)
    (proper_four he hA hB ha hb _ _)

theorem repeat_two (he : 0 < ε) (h₃ : Ranges 3) (h₄ : Ranges 4) (hp : Pairing.TwoLists) :
    ∃ A, 1 ≤ A ∧ RepeatAt 2 ε A := by
  obtain ⟨K,hK⟩ := Leading.tiled_endpoint (fun _ : Fin 4 => Nat.one_pos) h₄
    (by norm_num : (1:ℝ) ≤ 2) (half_pos he)
  obtain ⟨A,hA,ha⟩ := repeat_one (half_pos he) h₃ hp
  obtain ⟨B,hB,hb⟩ := two_at (half_pos he) hp
  have hM := hA.trans (le_max_left A B)
  exact repeat_of_local he ((one_le_pow₀ (n := 2) hM).trans (le_max_right _ _))
    (local_four (half_pos he).le hK hA hB ha hb) (fun _ _ _ _ => four_reduce)

end BoxMoments.Widths
