module

public import BoxMoments.Secants.Panel

/-!
# One or two independent digit tests

At most two first-coordinate labels occur for each test. If one
label or a pair of labels determines the input, count the fibre.
-/

@[expose] public section

open Finset

namespace BoxMoments.Secants

open Pairing

variable {q H K D g n m p k h r j l : ℕ} {a b : ℤ}
  {c d t : ZMod q} {E F : Points} {x y : Pt}

def label (n : ℕ) (x : Pt) : ZMod n := x.1

theorem label_iff : label n x = label n y ↔ (n:ℤ) ∣ y.1-x.1 :=
  ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _

namespace Panel

variable [NeZero q] (P : Panel c d a b H K D g E)

include P

theorem labels (u : Digit p k h q D g) (hf : F ⊆ E) (he : ∀ x ∈ F, phase c d x = t) :
    (F.image (label (k*p))).card ≤ 2 := by
  by_contra! hb
  obtain ⟨i,hi,j,hj,l,hl,hij,hil,hjl⟩ := two_lt_card.mp hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
  have hu : Digit p k h q D (depth t) := by rwa [← he x hx,P.target x (hf hx)]
  have hv : q ∣ depth t * D^3 := by rw [← he x hx,P.target x (hf hx)]; exact P.precision
  rcases hu.repeat (P.at_point (hf hx) (he x hx)) (P.at_point (hf hy) (he y hy))
      (P.at_point (hf hz) (he z hz)) P.first P.second
      (P.classes x (hf hx) y (hf hy)) (P.classes x (hf hx) z (hf hz))
      (P.classes z (hf hz) y (hf hy)) (P.box _ (hf hx)) (P.box _ (hf hy)) (P.box _ (hf hz))
      P.area P.modulus hv with hw | hw | hw
  · exact hij (label_iff.mpr hw)
  · exact hil (label_iff.mpr hw)
  · exact hjl (label_iff.mpr hw).symm

theorem single (u : Digit p k h q D g) (hf : F ⊆ E) (he : ∀ x ∈ F, phase c d x = t)
    (hi : ∀ x ∈ F, ∀ y ∈ F, Same (k*p) x y → x = y) : F.card ≤ 2 := by
  have hinj : Set.InjOn (label (k*p)) F := fun x hx y hy hl =>
    hi x hx y hy (P.agree (hf hx) (hf hy) ((he x hx).trans (he y hy).symm)
      u.dvd (label_iff.mp hl))
  exact (card_image_of_injOn hinj).symm.le.trans (P.labels u hf he)

theorem double (u : Digit p k h q D g) (v : Digit r j l q D g)
    (hf : F ⊆ E) (he : ∀ x ∈ F, phase c d x = t)
    (hi : ∀ x ∈ F, ∀ y ∈ F, Same (k*p) x y → Same (j*r) x y → x = y) :
    F.card ≤ 4 := by
  have hc : F.card ≤ ((F.image (label (k*p))) ×ˢ (F.image (label (j*r)))).card := by
    refine card_le_card_of_injOn (fun x => (label (k*p) x,label (j*r) x))
      (fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩) ?_
    intro x hx y hy hl
    have he' := (he x hx).trans (he y hy).symm
    exact hi x hx y hy
      (P.agree (hf hx) (hf hy) he' u.dvd (label_iff.mp (congrArg Prod.fst hl)))
      (P.agree (hf hx) (hf hy) he' v.dvd (label_iff.mp (congrArg Prod.snd hl)))
  rw [card_product] at hc
  exact hc.trans (Nat.mul_le_mul (P.labels u hf he) (P.labels v hf he))

end Panel

end BoxMoments.Secants
