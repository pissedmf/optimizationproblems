module

public import BoxMoments.Pairing.Codes

/-!
# Applying the rational-value estimate uniformly in bounded degrees
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

open Patch

def Values (D N₀ : ℕ) (δ ε : ℝ) : Prop :=
  ∀ b c : ℕ, b.Coprime c → b ≤ D → c ≤ D →
    ∀ N X Y : ℕ, N₀ ≤ N → (X : ℝ) * Y ≤ (N : ℝ)^(1-δ) →
    ∀ u : ℤ, IsUnit (u : ZMod N) →
    ∀ s : Points, (∀ z ∈ s, admissible N b c X Y u z) →
    ((s.image (ratio b c)).card : ℝ) ≤ (N : ℝ)^ε

theorem uniform_values (h : ∀ d, ChartSupply d) (D : ℕ)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) : ∃ N₀ : ℕ, Values D N₀ δ ε := by
  let I := {p : Fin (D+1) × Fin (D+1) // (p.1 : ℕ).Coprime p.2}
  have hf (i : I) := values_of_charts i.property (h _) δ ε hd he
  choose M hm using hf
  obtain ⟨N₀,hN⟩ := Finite.exists_le M
  refine ⟨N₀,?_⟩
  intro b c hbc hb hc N X Y hn hxy u hu s hs
  let i : I := ⟨(⟨b,Nat.lt_succ_of_le hb⟩,⟨c,Nat.lt_succ_of_le hc⟩),hbc⟩
  exact (hm i N X Y ((hN i).trans hn) hxy u hu s hs).le

variable {q N r H K D A a b h X Y N₀ : ℕ} {c d : ZMod q} {k : Key}
  {E F : Points} {f : ℤ × ℤ → Entry} {δ ε : ℝ}

theorem compatible_unit [NeZero N] (hne : F.Nonempty)
    (h : ∀ z ∈ F, ∀ w ∈ F, Compatible N k z w) :
    ∃ u : ℤ, IsUnit (u : ZMod N) ∧ ∀ z ∈ F, (z.1 : ZMod N)^k.first =
      (u : ZMod N) * (z.2 : ZMod N)^k.second := by
  obtain ⟨w,hw⟩ := hne
  obtain ⟨hx,hy,_⟩ := h w hw w hw
  let a := (w.1 : ZMod N)^k.first
  let b := (w.2 : ZMod N)^k.second
  have hb : IsUnit b := hy.pow _
  have ht : (((a*b⁻¹).val : ℤ) : ZMod N) = a*b⁻¹ := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  refine ⟨(a*b⁻¹).val, by rw [ht]; exact (hx.pow _).mul (unit_inverse hb),?_⟩
  intro z hz
  rw [ht]
  apply hb.mul_right_cancel
  rw [mul_right_comm _ ((z.2 : ZMod N)^k.second) b,mul_assoc a,
    ZMod.inv_mul_of_unit _ hb,mul_one]
  exact (h z hz w hw).2.2

theorem count_quotients [NeZero N] (hv : Values D N₀ δ ε)
    (hp : Packet c d H K h D A a b E f k) (hs : F ⊆ E) (hn : N₀ ≤ N)
    (hxy : (↑(A*H/k.X : ℕ) : ℝ) * ↑(A*K/k.Y : ℕ) ≤ (N : ℝ)^(1-δ))
    (hc : ∀ z ∈ F, ∀ w ∈ F, Compatible N k ((f z).pair k) ((f w).pair k)) :
    ((F.image (ratioKey k f)).card : ℝ) ≤ (N : ℝ)^ε := by
  let t := F.image (fun z => (f z).pair k)
  have ht : F.image (ratioKey k f) = t.image (ratio k.first k.second) := by
    unfold t
    rw [image_image]; rfl
  rw [ht]
  rcases t.eq_empty_or_nonempty with he | he
  · rw [he,image_empty,card_empty,Nat.cast_zero]
    positivity
  have hu : ∀ z ∈ t, ∀ w ∈ t, Compatible N k z w := by
    intro z hz w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact hc x hx y hy
  obtain ⟨u,hu',heq⟩ := compatible_unit he hu
  obtain ⟨hb,hb',hc'⟩ := hp.good.powers
  refine hv _ _ hb hb' hc' _ _ _ hn hxy u hu' _ ?_
  intro z hz
  obtain ⟨hz1,hz2,_⟩ := hu _ hz _ hz
  refine ⟨?_,?_,hz1,hz2,heq z hz⟩
  all_goals
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨W,hw⟩ := hp.realized _ (hs hx)
    have hf := W.box (hw ▸ hp.same _ (hs hx) : W.entry.key q = k)
    rw [hw] at hf
  · exact hf.1
  · exact hf.2

end BoxMoments.Pairing
