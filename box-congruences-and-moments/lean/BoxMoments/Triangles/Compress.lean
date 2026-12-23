module

public import BoxMoments.Triangles.Span

/-!
# Rescaling the two residue classes on a fixed-coordinate fibre
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods.Triangle

open Patch Finset

variable {T : Triangle} {E : Points} {X Y Z m : ℕ} {f : Triple → ℤ}

def Fixed (E : Points) := ∀ s ∈ E, ∀ t ∈ E, three s = three t

def Step (E : Points) (f : Triple → ℤ) (m : ℕ) :=
  ∀ s ∈ E, ∀ t ∈ E, (m:ℤ) ∣ f s - f t

theorem Fixed.facts (h : Fixed E) (hs : T.Sites E X Y Z) :
    Step E one T.L ∧ Step E two T.R ∧ Set.InjOn one E ∧ Set.InjOn two E := by
  refine ⟨?_,?_,fun s hu t hv hx => hs.fixXZ hu hv hx (h s hu t hv),
    fun s hu t hv hy => hs.fixYZ hu hv hy (h s hu t hv)⟩
  · intro s hu t hv
    have ht := (hs.solves s hu).2.1
    rw [h s hu t hv] at ht
    exact Edge.fix_right ht (hs.solves t hv).2.1
  intro s hu t hv
  have ht := (hs.solves s hu).2.2
  rw [h s hu t hv] at ht
  exact Edge.fix_right ht (hs.solves t hv).2.2

def compress (f : Triple → ℤ) (m : ℕ) (u : Triple) (s : Triple) := (f s - f u)/(m:ℤ)

theorem Step.recover (h : Step E f m) {u s : Triple} (hu : u ∈ E) (hs : s ∈ E) :
    rescale (f u) m (compress f m u s) = f s := by
  rw [rescale,Int.cast_id,compress,Int.mul_ediv_cancel' (h s hs u hu)]
  ring

theorem Step.tight (h : Step E f m) (hi : Set.InjOn f E) (hw : Spread E f X)
    (hc : 1 < E.card) : m < X := by
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp hc
  have hp := Int.natAbs_pos.mpr (sub_ne_zero.mpr (show f x ≠ f y from fun he => hn (hi hx hy he)))
  exact (Nat.le_of_dvd hp (Int.natCast_dvd.mp (h x hx y hy))).trans_lt (hw x hx y hy)

theorem Step.restrict (h : Step E f m) (hm : 0 < m) (hi : Set.InjOn f E)
    (hw : Spread E f X) {u : Triple} (hu : u ∈ E) :
    Set.InjOn (compress f m u) E ∧ Spread E (compress f m u) (X/m+1) := by
  constructor
  · intro x hx y hy he
    apply hi hx hy
    rw [← h.recover hu hx,← h.recover hu hy,he]
  intro x hx y hy
  have he : (m:ℤ)*(compress f m u x - compress f m u y) = f x - f y := by
    have hl := h.recover hu hx
    have hr := h.recover hu hy
    unfold rescale at hl hr
    linear_combination hl - hr
  have hl := hw x hx y hy
  rw [← he,Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at hl
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm).mpr hl.le)

structure Compressed (T : Triangle) (E : Points) (X Y : ℕ) where
  a : ℤ
  b : ℤ
  U : SiteSet
  count : U.card = E.card
  x : T.L < X
  y : T.R < Y
  first : Spread U Prod.fst (X/T.L+1)
  second : Spread U Prod.snd (Y/T.R+1)
  inj₁ : Set.InjOn Prod.fst (U : Set (ℤ × ℤ))
  inj₂ : Set.InjOn Prod.snd (U : Set (ℤ × ℤ))
  batch : Batch T.M 2 U [(T.center.scaled a b T.L T.R,T.M)]

theorem Fixed.compressible (h : Fixed E) (hs : T.Sites E X Y Z) (hc : 1 < E.card) :
    Nonempty (Compressed T E X Y) := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.facts hs
  obtain ⟨hi,hw⟩ := h₁.restrict T.hl h₃ hs.box.first hu
  obtain ⟨hj,hv⟩ := h₂.restrict T.hr h₄ hs.box.second hu
  let φ (s : Triple) := (compress one T.L u s,compress two T.R u s)
  refine ⟨⟨one u,two u,E.image φ,card_image_of_injOn (fun _ hx _ hy he =>
    hi hx hy (congrArg Prod.fst he)),h₁.tight h₃ hs.box.first hc,h₂.tight h₄ hs.box.second hc,
    Spread.image_of_eq hw φ (fun _ => rfl),Spread.image_of_eq hv φ (fun _ => rfl),?_,?_,?_⟩⟩
  · intro x hx y hy he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact congrArg φ (hi hs ht he)
  · intro x hx y hy he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact congrArg φ (hj hs ht he)
  apply Good.single _ (by decide)
  apply T.center.scaled_good T.mr.symm
  intro z hz
  obtain ⟨s,ht,rfl⟩ := mem_image.mp hz
  simp only [φ,h₁.recover hu ht,h₂.recover hu ht]
  exact (hs.solves s ht).1

end BoxMoments.Periods.Triangle
