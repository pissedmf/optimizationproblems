module

public import BoxMoments.Geometry.Exclusion
public import BoxMoments.Counting.Endpoint

/-!
# The partial-coefficient theorem from fixed geometric inputs

A failure of uniformity in translated boxes produces one sequence of
failures of polynomial modulus, with volume as scale. The negative
height argument excludes it. This removes the strict counting assumption
from subsequent applications whenever the model hypotheses are supplied.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Geometry

open Support Asymptotic Modulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
variable {γ α : ℝ} {pairs : Datum → Prop}

theorem large_box {H : ι → ℕ} (hH : ∀ i, 0 < H i) {E : Finset (ι → ℤ)}
    {a : ι → ℤ} (he : E ⊆ sites a H) (ha : 0 ≤ α)
    {n : ℕ} (hc : (n : ℝ) * volume H ^ α < E.card) : n < boxSize H := by
  have hm := volume_ge_one hH
  have h := (le_mul_of_one_le_right (Nat.cast_nonneg n) (Real.one_le_rpow hm ha)).trans_lt hc
  rw [← Nat.cast_lt (α := ℝ),boxSize_cast,← sites_card a]
  exact h.trans_le (Nat.cast_le.mpr (card_le_card he))

omit [DecidableEq ι] in
theorem many_of_failure (S : Scale) (E : Sites ι) (L : ℕ → ι → ℕ)
    (hm : ∀ i, S.N i = boxSize (L i))
    (hc : ∀ i, ((i+2 : ℕ) : ℝ) * volume (L i) ^ α < (E i).card) :
    Many S α E := by
  intro C
  filter_upwards [(eventually_ge_atTop C).filter_mono Nat.hyperfilter_le_atTop] with i hi
  rw [hm,boxSize_cast]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : C ≤ i+2))
    (Real.rpow_nonneg (volume_nonneg _) _)) (hc i)

theorem leading_strict [Nonempty ι] (hv : Truncated pairs) (models : Models pairs d)
    (hd : ∀ j, 0 < d j) (ha : 0 < α) (hg : 0 < γ) :
    ∃ K, Leading.Strict d α γ K := by
  classical
  by_contra! h
  obtain ⟨b,hb⟩ := Modulus.reduce d γ
  have failure (i : ℕ) :
      ∃ (L : ι → ℕ) (E : Finset (ι → ℤ)) (q : ℕ) (v : Grid.rect d → ZMod q),
        (∀ j, 0 < L j) ∧ i+2 < boxSize L ∧ E ⊆ sites 0 L ∧ 1 < q ∧ q ≤ boxSize L^b ∧
        (∀ z ∈ E, Leading.Strong d (extend d v) L γ z) ∧
        ((i+2 : ℕ) : ℝ) * volume L ^ α < E.card := by
    by_contra hn
    apply h ((i+2 : ℕ) : ℝ)
    refine ⟨Nat.cast_nonneg _,?_⟩
    intro q hq c a L hL E he hg'
    by_contra! hc
    apply hn
    have hl := large_box hL he ha.le hc
    have hz (z) (hz : z ∈ translate a E) :
        Leading.Strong d (Grid.shift (Grid.rect d) c (fun j => (a j : ZMod q))) L γ z := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (hg' x hx).translate hd
    have hs := translate_subset he
    obtain ⟨N,hn,hu,v,hv'⟩ := hb q hq _ L hL (by omega) _ hs hz
    exact ⟨L,_,N,v,hL,hl,hs,hn,hu,hv',by rwa [translate_card]⟩
  choose L E q v hL hl hs hq hu hg' hc using failure
  let S : Scale := ⟨fun i => boxSize (L i),fun i => by have := hl i; omega,
    fun i => by have := hl i; omega⟩
  let D : Coefficients S (Grid.rect d) b :=
    ⟨q,v,Eventually.of_forall fun i => ⟨Nat.lt_trans Nat.one_pos (hq i),hu i⟩⟩
  exact exclude_leading hv models Fintype.card_pos ha hg L hL (fun _ => rfl) D E hs hg'
    (many_of_failure S E L (fun _ => rfl) hc)

def Restrictions (pairs : Datum → Prop) (d : ι → ℕ) :=
  ∀ A : Finset ι, A.Nonempty → Models pairs (keep A d)

omit [Fintype ι] in
theorem leading_ranges (hv : Truncated pairs) (hm : Restrictions pairs d)
    (hd : ∀ j, 0 < d j) : Leading.StrictRanges d := by
  intro A hA α ha _ γ hg
  have : Nonempty A := hA.to_subtype
  exact leading_strict hv (hm A hA) (fun j => hd j.val) ha hg

theorem partial_coefficients [Nonempty ι] (hv : Truncated pairs) (hm : Restrictions pairs d)
    (hd : ∀ j, 0 < d j) {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ K, Leading.Tiled d C ε K :=
  Leading.tiled_endpoint hd (leading_ranges hv hm hd) hc he

end BoxMoments.Geometry
