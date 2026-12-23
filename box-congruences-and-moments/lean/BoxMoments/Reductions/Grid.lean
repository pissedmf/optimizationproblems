module

public import BoxMoments.Reductions.Edge

/-!
# Original coordinates, three class moduli and three reduced equations
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Reductions

open Periods Periods.Triangle Patch Finset

structure Grid where
  p : ℕ
  r : ℕ
  s : ℕ
  P : ℕ
  R : ℕ
  S : ℕ
  M : ℕ
  L : ℕ
  N : ℕ
  core : Link p P M
  left : Link s S L
  right : Link r R N
  ps : P.Coprime S
  pr : P.Coprime R
  sr : S.Coprime R
  ml : M.Coprime L
  mn : M.Coprime N
  ln : L.Coprime N

namespace Grid

variable (g : Grid)

def DX := g.P*g.S
def DY := g.P*g.R
def DZ := g.S*g.R

theorem dx : 0 < g.DX := Nat.mul_pos g.core.positive g.left.positive
theorem dy : 0 < g.DY := Nat.mul_pos g.core.positive g.right.positive
theorem dz : 0 < g.DZ := Nat.mul_pos g.left.positive g.right.positive

structure At (t x : Triple) : Prop where
  core : g.core.At (one t) (one x) (two x)
  left : g.left.At (two t) (one x) (three x)
  right : g.right.At (three t) (two x) (three x)

structure Classes (E : Points) : Prop where
  first : Step E one g.DX
  second : Step E two g.DY
  third : Step E three g.DZ

structure Region (E : Points) (X Y Z : ℕ) : Prop where
  classes : g.Classes E
  box : Box E (g.DX*X) (g.DY*Y) (g.DZ*Z)
  x : 0 < X
  y : 0 < Y
  z : 0 < Z
  first : X ≤ g.M*g.L
  second : Y ≤ g.M*g.N
  third : Z ≤ g.L*g.N

def translate (x y : Triple) : Triple :=
  (compress one g.DX x y,compress two g.DY x y,compress three g.DZ x y)

variable {g} {x y t : Triple} {E F : Points} {X Y Z : ℕ}

theorem Region.subset (h : g.Region E X Y Z) (hf : F ⊆ E) : g.Region F X Y Z :=
  ⟨⟨fun _ hx _ hy => h.classes.first _ (hf hx) _ (hf hy),
    fun _ hx _ hy => h.classes.second _ (hf hx) _ (hf hy),
    fun _ hx _ hy => h.classes.third _ (hf hx) _ (hf hy)⟩,
    ⟨h.box.first.subset hf,h.box.second.subset hf,h.box.third.subset hf⟩,
    h.x,h.y,h.z,h.first,h.second,h.third⟩

theorem Classes.inj (h : g.Classes E) (hx : x ∈ E) : Set.InjOn (g.translate x) E := by
  intro y hy u hu he
  have h₁ := congrArg one he
  have h₂ := congrArg two he
  have h₃ := congrArg three he
  refine Prod.ext (show one y = one u from ?_)
    (Prod.ext (show two y = two u from ?_) (show three y = three u from ?_))
  · exact (h.first.recover hx hy).symm.trans
      ((congrArg (rescale (one x) g.DX) h₁).trans (h.first.recover hx hu))
  · exact (h.second.recover hx hy).symm.trans
      ((congrArg (rescale (two x) g.DY) h₂).trans (h.second.recover hx hu))
  exact (h.third.recover hx hy).symm.trans
    ((congrArg (rescale (three x) g.DZ) h₃).trans (h.third.recover hx hu))

theorem divide_spread {f : Triple → ℤ} {n : ℕ} (hs : Step E f n)
    (hx : x ∈ E) (h : Spread E f (n*X)) : Spread E (compress f n x) X := by
  intro y hy z hz
  have he : (n:ℤ)*(compress f n x y - compress f n x z) = f y - f z := by
    have hu := hs.recover hx hy
    have hv := hs.recover hx hz
    unfold rescale at hu hv
    linear_combination hu - hv
  have hw := h y hy z hz
  rw [← he,Int.natAbs_mul,Int.natAbs_natCast] at hw
  exact Nat.lt_of_mul_lt_mul_left hw

theorem Region.shift (h : g.Region E X Y Z) (hx : x ∈ E) :
    Box (E.image (g.translate x)) X Y Z :=
  ⟨Spread.image_of_eq (divide_spread h.classes.first hx h.box.first) _ (fun _ => rfl),
    Spread.image_of_eq (divide_spread h.classes.second hx h.box.second) _ (fun _ => rfl),
    Spread.image_of_eq (divide_spread h.classes.third hx h.box.third) _ (fun _ => rfl)⟩

namespace At

variable (h : g.At t x)

theorem coreBase (h : g.At t x) : g.core.Base g.S g.R (one t) (one x) (two x) :=
  ⟨h.core,g.ps.symm.of_dvd_right g.core.mark,g.pr.symm.of_dvd_right g.core.mark⟩

theorem leftBase (h : g.At t x) : g.left.Base g.P g.R (two t) (one x) (three x) :=
  ⟨h.left,g.ps.of_dvd_right g.left.mark,g.sr.symm.of_dvd_right g.left.mark⟩

theorem rightBase (h : g.At t x) : g.right.Base g.P g.S (three t) (two x) (three x) :=
  ⟨h.right,g.pr.of_dvd_right g.right.mark,g.sr.of_dvd_right g.right.mark⟩

def triangle : Triangle :=
  ⟨g.M,g.L,g.N,g.core.modulus,g.left.modulus,g.right.modulus,
    g.ml,g.mn,g.ln,h.coreBase.edge,h.leftBase.edge,h.rightBase.edge⟩

theorem sites (hr : g.Region E X Y Z) (hx : x ∈ E) (hs : ∀ y ∈ E, g.At t y) :
    h.triangle.Sites (E.image (g.translate x)) X Y Z := by
  refine ⟨hr.shift hx,?_,hr.x,hr.y,hr.z,hr.first,hr.second,hr.third⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  have h₁ := hr.classes.first.recover hx hy
  have h₂ := hr.classes.second.recover hx hy
  have h₃ := hr.classes.third.recover hx hy
  unfold DX at h₁
  unfold DY at h₂
  unfold DZ at h₃
  refine ⟨h.coreBase.solves ?_,h.leftBase.solves ?_,h.rightBase.solves ?_⟩
  · simp only [one,two,translate,DX,DY] at h₁ h₂ ⊢
    rw [h₁,h₂]
    exact (hs y hy).core
  · change g.left.At _ (rescale (one x) (g.S*g.P) (compress one g.DX x y))
      (rescale (three x) (g.S*g.R) (compress three g.DZ x y))
    rw [mul_comm g.S g.P]
    unfold DX DZ
    rw [h₁,h₃]
    exact (hs y hy).left
  change g.right.At _ (rescale (two x) (g.R*g.P) (compress two g.DY x y))
    (rescale (three x) (g.R*g.S) (compress three g.DZ x y))
  rw [mul_comm g.R g.P,mul_comm g.R g.S]
  unfold DY DZ
  rw [h₂,h₃]
  exact (hs y hy).right

end At

end Grid

end BoxMoments.Reductions
