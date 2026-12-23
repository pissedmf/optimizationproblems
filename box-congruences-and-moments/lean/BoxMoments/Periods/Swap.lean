module

public import BoxMoments.Periods.Passage

/-!
# Exchanging the two coordinates of an edge
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods

open Patch Finset

variable {m l r X Y Z d : ℕ} {S : Frame} {E : Points}

def Edge.swap (e : Edge m) : Edge m where
  A := e.B
  B := e.A
  C := e.C
  regular p hp hd := by
    obtain ⟨ha,hb,hc⟩ := e.regular p hp hd
    exact ⟨hb,ha,hc⟩

theorem Edge.swap_iff {R : Type*} [CommRing R] (e : Edge m) (x y : R) :
    e.swap.Solves y x ↔ e.Solves x y := by
  have he : e.swap.value y x = e.value x y := by simp only [value,swap]; ring
  rw [Solves,Solves,he]

def exchange (t : Triple) : Triple := (two t,one t,three t)

theorem exchange_twice (t : Triple) : exchange (exchange t) = t := rfl

theorem exchange_size (E : Points) : (E.image exchange).card = E.card :=
  card_image_of_injective _ (Function.LeftInverse.injective exchange_twice)

theorem Spread.image_of_eq {ι κ : Type*} [DecidableEq κ] {U : Finset ι}
    {f : ι → ℤ} {g : κ → ℤ} (h : Patch.Spread U f X) (r : ι → κ)
    (he : ∀ i, g (r i) = f i) : Patch.Spread (U.image r) g X := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  rw [he,he]
  exact h x hx y hy

theorem Box.exchange (h : Box E X Y Z) : Box (E.image Periods.exchange) Y X Z :=
  ⟨Spread.image_of_eq h.second _ (fun _ => rfl),Spread.image_of_eq h.first _ (fun _ => rfl),
    Spread.image_of_eq h.third _ (fun _ => rfl)⟩

def Frame.System.swap (J : System S) : System S.swap :=
  ⟨J.prime,J.odd,J.lower,J.upper,J.C,J.unit,J.right,J.left⟩

theorem Frame.System.on_swap (J : System S) (h : J.On E) : J.swap.On (E.image exchange) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  have hv := h t ht
  exact ⟨(J.core.swap_iff _ _).mpr hv.1,hv.2.2,hv.2.1⟩

def Piece.reverse {e : Edge m} {f : Edge l} {g : Edge r}
    (W : Piece e.swap g f (E.image exchange) d) : Piece e f g E d where
  X := W.Y
  Y := W.X
  Z := W.Z
  nodes := W.nodes
  point t ht := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (W.point t ht)
    exact (show param3 W.Y W.X W.Z t = x from congrArg exchange he.symm).symm ▸ hx
  inj := fun _ ht _ hu he => W.inj ht hu (congrArg exchange he)
  first := W.second
  second := W.first
  third := W.third
  center := (e.swap_iff _ _).mp W.center
  left := W.right
  right := W.left

end BoxMoments.Periods
