module

public import BoxMoments.Secants.Ratio
public import BoxMoments.Secants.Square

/-!
# Four neighbours suffice

Control both degrees of the graph on the observed residue classes.
This avoids choosing simultaneous square roots at the two primes.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Secants

open Pairing

variable {q p r H K : ℕ} {a b : ℤ} {c d : ZMod q} {E F : Points}

theorem card_four {α : Type*} (U : Sixth p r q) (s : Finset α) (z : α → ZMod (testMod p r))
    (hi : Set.InjOn z s) (hu : ∀ x ∈ s, IsUnit (z x))
    (he : ∀ x ∈ s, ∀ y ∈ s, (z x)^2 = (z y)^2) : s.card ≤ 4 := by
  let : NeZero (testMod p r) :=
    ⟨(Nat.mul_pos (pow_pos U.first.pos _) (pow_pos U.second.pos _)).ne'⟩
  rcases s.eq_empty_or_nonempty with hs | ⟨x,hx⟩
  · simp [hs]
  let L : Finset (ZMod (p^4)) := {red (p^4) (z x),-red (p^4) (z x)}
  let R : Finset (ZMod (r^3)) := {red (r^3) (z x),-red (r^3) (z x)}
  have h : s.card ≤ (L ×ˢ R).card := by
    refine card_le_card_of_injOn (fun y => (red (p^4) (z y),red (r^3) (z y))) ?_ ?_
    · intro y hy
      exact mem_product.mpr
        ⟨project_roots U.first U.odd (by decide) (dvd_mul_right _ _) (hu x hx) (he x hx y hy),
         project_roots U.second (U.odd.trans U.order) (by decide) (dvd_mul_left _ _)
           (hu x hx) (he x hx y hy)⟩
    intro y hy w hw ht
    exact hi hy hw (glue (show testMod p r = p^4*r^3 from rfl) (U.cop.pow 4 3)
      (congrArg Prod.fst ht) (congrArg Prod.snd ht))
  rw [card_product] at h
  exact h.trans (Nat.mul_le_mul card_le_two card_le_two)

variable [NeZero q]

theorem sparse (U : Sixth p r q) (P : Panel c d a b H K (base p r) (p^2) E)
    (hf : F ⊆ E) (hm : ∀ x ∈ F, Paired p r c d E x) :
    Sparse F (residue (testMod p r)) (residue (testMod p r)) 4 := by
  let M := testMod p r
  let T := F.image (Prod.map (residue M) (residue M))
  have hu : ∀ z ∈ T, IsUnit z.1 ∧ IsUnit z.2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨red_input U.divides (P.units x (hf hx)).1,red_input U.divides (P.units x (hf hx)).2⟩
  have he : ∀ z ∈ T, ∀ w ∈ T, z.1^2*w.2^2 = w.1^2*z.2^2 := by
    intro z hz w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact squared U P (hf hx) (hf hy) (hm x hx) (hm y hy)
  have h4 : ⌊(4:ℝ)⌋₊ = 4 := by norm_num
  change DegreeLE T Prod.fst _ ∧ DegreeLE T Prod.snd _
  rw [h4]
  constructor
  · intro i
    refine card_four U _ Prod.snd ?_ (fun z hz => (hu z (mem_filter.mp hz).1).2) ?_
    · intro z hz w hw he'
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he'
    intro z hz w hw
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have hh := he z hz w hw
    rw [hw'.trans hz'.symm] at hh
    exact ((hu z hz).1.pow 2).mul_right_inj.mp hh.symm
  · intro i
    refine card_four U _ Prod.fst ?_ (fun z hz => (hu z (mem_filter.mp hz).1).1) ?_
    · intro z hz w hw he'
      exact Prod.ext he' ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    intro z hz w hw
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have hh := he z hz w hw
    rw [hw'.trans hz'.symm] at hh
    exact ((hu z hz).2.pow 2).mul_left_inj.mp hh

end BoxMoments.Secants
