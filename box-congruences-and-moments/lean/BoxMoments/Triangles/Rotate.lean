module

public import BoxMoments.Triangles.Fixed

/-!
# Rotating coordinates and the three volume inequalities
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods.Triangle

open Patch Finset Filter

variable {T : Triangle} {X Y Z G k d : ℕ} {E : Points} {α : ℝ}

def rotate (T : Triangle) : Triangle :=
  ⟨T.R,T.M,T.L,T.hr,T.hm,T.hl,T.mr.symm,T.lr.symm,T.ml,T.right,T.center.swap,T.left.swap⟩

theorem rotate_N (T : Triangle) : T.rotate.N = T.N := by simp only [N,rotate]; ring

def cycle (t : Triple) : Triple := (two t,three t,one t)

def rot (E : Points) := E.image cycle

theorem cycle_inj : Function.Injective cycle :=
  Function.LeftInverse.injective (g := fun t => cycle (cycle t)) (fun _ => rfl)

theorem rot_card (E : Points) : (rot E).card = E.card := card_image_of_injective _ cycle_inj

theorem Sites.rotate (h : T.Sites E X Y Z) : T.rotate.Sites (rot E) Y Z X := by
  refine ⟨⟨Spread.image_of_eq h.box.second cycle (fun _ => rfl),
    Spread.image_of_eq h.box.third cycle (fun _ => rfl),
    Spread.image_of_eq h.box.first cycle (fun _ => rfl)⟩,?_,h.y,h.z,h.x,
    h.second.trans_eq (mul_comm _ _),h.third.trans_eq (mul_comm _ _),h.first⟩
  intro z hz
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
  obtain ⟨hc,hl,hr⟩ := h.solves s hs
  exact ⟨hr,(T.center.swap_iff _ _).mpr hc,(T.left.swap_iff _ _).mpr hl⟩

abbrev Curve (T : Triangle) (E : Points) (d : ℕ) := Piece T.center T.left T.right E d

def back (W : T.rotate.Curve (rot E) d) : T.Curve E d where
  X := W.Z
  Y := W.X
  Z := W.Y
  nodes := W.nodes
  point t ht := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (W.point t ht)
    have hh : x = param3 W.Z W.X W.Y t := congrArg (fun s => cycle (cycle s)) he
    exact hh ▸ hx
  inj := fun _ ht _ hu he => W.inj ht hu (congrArg cycle he)
  first := W.third
  second := W.first
  third := W.second
  center := (T.center.swap_iff _ _).mp W.left
  left := (T.left.swap_iff _ _).mp W.right
  right := W.center

structure Budget (T : Triangle) (X Y Z G : ℕ) : Prop where
  xy : T.Cost X Y Z G
  yz : T.rotate.Cost Y Z X G
  zx : T.rotate.rotate.Cost Z X Y G

theorem Budget.rotate (h : T.Budget X Y Z G) : T.rotate.Budget Y Z X G :=
  ⟨h.yz,h.zx,h.xy⟩

structure Light (E : Points) (M : ℝ) : Prop where
  x : FibreBound E one M
  y : FibreBound E two M
  z : FibreBound E three M

theorem light (h : FixedBound G k α) (hn : T.N ≤ G^k) (hs : T.Sites E X Y Z)
    (hb : T.Budget X Y Z G) : Light E ((G:ℝ)^α) := by
  have h₁ := h (T.rotate_N.trans_le hn) hs.rotate hb.yz
  have h₂ := h (T.rotate.rotate_N.trans_le (T.rotate_N.trans_le hn)) hs.rotate.rotate hb.zx
  have hrot {U : Points} {f g : Triple → ℤ} (he : ∀ t, g (cycle t) = f t)
      (hu : FibreBound (rot U) g ((G:ℝ)^α)) : FibreBound U f ((G:ℝ)^α) := by
    have hv := hu.pull cycle (fun _ hi => mem_image_of_mem _ hi) cycle_inj.injOn
    simpa only [he] using hv
  exact ⟨hrot (fun _ => rfl) h₁,hrot (g := one) (fun _ => rfl)
    (hrot (fun _ => rfl) h₂),h hn hs hb.xy⟩

end BoxMoments.Periods.Triangle
