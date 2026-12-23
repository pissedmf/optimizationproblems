module

public import BoxMoments.Reductions.Cubic

/-!
# The weighted fixed-class profile for the three cubes
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Reductions.Grid

open Periods Periods.Triangle CubeRatios Finset

variable {g : Grid} {E : Points} {X Y Z G k d : ℕ} {α : ℝ}
  {γ : Type*} [DecidableEq γ] [Fintype γ] {z : Triple → γ}

def size (g : Grid) := g.M*g.L*g.N

theorem size_left (g : Grid) : g.L ≤ g.size :=
  (Nat.le_mul_of_pos_left _ g.core.modulus).trans (Nat.le_mul_of_pos_right _ g.right.modulus)

theorem size_right (g : Grid) : g.N ≤ g.size :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos g.core.modulus g.left.modulus)

def tagSet [NeZero g.p] {t x : Triple} (h : g.At t x) (G d X Y Z : ℕ) :=
  tags G d X Y Z g.coeffA g.coeffB (read g.s h.triangle.left) (read g.r h.triangle.right)

omit [DecidableEq γ] [Fintype γ] in
theorem Cubic.control [NeZero g.p] (hc : g.Cubic) (hr : Ready G k d α) (hn : g.size ≤ G^k)
    (hb : g.Region E X Y Z) (hv : X*Y*Z*G^4 ≤ g.p*g.r*g.s)
    (hz : g.Targets E z g.Cancelled) {t x : Triple} (hx : x ∈ E) (h : g.At t x) :
    Control E z (tagSet h G d X Y Z) ((G:ℝ)^(α/4)) := by
  constructor
  · intro y hy
    obtain ⟨_,_,hu⟩ := hz.at_site hy
    exact ⟨unit2 hu.core.left,unit2 hu.core.right⟩
  · intro U hu v hf hj
    rcases U.eq_empty_or_nonempty with rfl|⟨u,hi⟩
    · rw [card_empty,Nat.cast_zero]; positivity
    obtain ⟨w,hw,ht⟩ := hz.fibre hu hi hf
    have he := ht u hi
    have hsub := hb.subset hu
    have hj' := hj u hi
    unfold tagSet at hj'
    rw [hb.classes.same_left hc.s hx (hu hi) h he,
      hb.classes.same_right hc.r hx (hu hi) h he] at hj'
    have ht' := off_list hr.curves (hc.reduced he hw) hn (he.sites hsub hi ht) hr.large
      hv he.direction hj'
    rw [card_image_of_injOn (hsub.classes.inj hi)] at ht'
    exact ht'.le
  intro U hu v hf i hj
  rcases U.eq_empty_or_nonempty with rfl|⟨u,hi⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  obtain ⟨w,hw,ht⟩ := hz.fibre hu hi hf
  have he := ht u hi
  have hsub := hb.subset hu
  have heq : ∀ y ∈ U.image (g.translate u), (one y:ZMod g.p) = 0 := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact hsub.classes.extra hc.p hi hp ((hj p hp).trans (hj u hi).symm)
  have ht' := CubeExtraction.refined hr.curves (hc.reduced he hw) hn (he.sites hsub hi ht) hv 0 heq
  rw [card_image_of_injOn (hsub.classes.inj hi)] at ht'
  exact ht'.le

theorem Cubic.profile (hc : g.Cubic) (hr : Ready G k d α) (hn : g.size ≤ G^k)
    (hb : g.Region E X Y Z) (hv : X*Y*Z*G^4 ≤ g.p*g.r*g.s) (hz : g.Targets E z g.Cancelled)
    {I J K : Finset ℤ} (he : E ⊆ I ×ˢ (J ×ˢ K)) (w v u : ℤ → ℂ) :
    profNorm E z (pairWeight w (pairWeight v u)) ≤
      (G:ℝ)^α * (twoNorm I w * (twoNorm J v * twoNorm K u)) := by
  rcases E.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact CubeRatios.count hr he (by intro i; simp [fibre]; positivity) w v u
  let : NeZero g.p := ⟨g.core.prime.ne_zero⟩
  obtain ⟨t,_,h⟩ := hz.at_site hx
  have ho := lt_of_le_of_ne g.core.prime.two_le g.core.odd.symm
  have hl := (Nat.le_of_dvd g.left.modulus g.left.remaining).trans (g.size_left.trans hn)
  have hu := (Nat.le_of_dvd g.right.modulus g.right.remaining).trans (g.size_right.trans hn)
  exact CubeRatios.profile hr he g.core.prime ho g.right.prime g.left.prime hu hl
    (hc.control hr hn hb hv hz hx h) w v u

end BoxMoments.Reductions.Grid
