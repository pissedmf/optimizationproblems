module

public import BoxMoments.Support.Minimal
public import BoxMoments.Support.Sequences

/-!
# Integer points and their support over a field of bounded-height sequences
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.Support

open Asymptotic

variable {A ι : Type*} {V T E : GroupOf A}

theorem each [Nonempty A] {P : ℕ → A → Prop} :
    (∀ x, On x T → ∀ᶠ i in U, P i (x i)) ↔ ∀ᶠ i in U, ∀ y ∈ T i, P i y := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨x,hx⟩ := select hn
    obtain ⟨i,hi,he⟩ := (hx.and (h x (hx.mono fun _ z => z.1))).exists
    exact hi.2 he
  · intro h x hx
    exact (h.and hx).mono fun _ z => z.1 _ z.2

abbrev Sites (ι : Type*) := GroupOf (ι → ℤ)

/-- A polynomial bound on each translated coordinate. -/
def Bounded (S : Scale) (E : Sites ι) : Prop :=
  ∃ b : ℕ, ∀ᶠ i in U, ∀ z ∈ E i, ∀ j, (z j).natAbs ≤ S.N i ^ b

namespace Bounded

variable {S : Scale} {E T : Sites ι} (h : Bounded S E)

theorem subset (h : Bounded S E) (g : Within T E) : Bounded S T := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,(hb.and g).mono fun _ hi z hz => hi.1 z (hi.2 hz)⟩

theorem small {x : ℕ → ι → ℤ} (h : Bounded S E) (hx : On x E) (j : ι) :
    (fun i => x i j) ∈ S.source := by
  obtain ⟨b,hb⟩ := h
  exact ⟨_,rfl,b,(hb.and hx).mono fun _ hi => hi.1 _ hi.2 j⟩

include h in
def row (x : ℕ → ι → ℤ) (hx : On x E) : ι → S.source :=
  fun j => ⟨_,h.small hx j⟩

def coordinate (h : Bounded S E) (x : ℕ → ι → ℤ) : ι → S.ground := by
  classical
  exact if hx : On x E then S.reduce ∘ h.row x hx else 0

theorem coordinate_eq {x : ℕ → ι → ℤ} (hx : On x E) :
    h.coordinate x = S.reduce ∘ h.row x hx := by
  simp only [coordinate,dite_eq_left hx]

variable [Fintype ι]

def reading (h : Bounded S E) : Reading E ι S.ground where
  value := h.coordinate
  separates := by
    intro x y hx hy hxy he
    rw [h.coordinate_eq hx,h.coordinate_eq hy] at he
    have hz : ∀ᶠ i in U, ∀ j, x i j = y i j :=
      eventually_all.mpr fun j => Scale.reduce_equal.mp
        (show S.reduce (h.row x hx j) = S.reduce (h.row y hy j) from congrFun he j)
    obtain ⟨_,hi,hj⟩ := (hz.and hxy).exists
    exact hj (funext hi)
  localize := by
    intro f
    obtain ⟨F,hF⟩ := Scale.zero_test f
    refine ⟨fun i z => eval z (MvPolynomial.map (S.read i) F) = 0,?_⟩
    intro x hx
    rw [h.coordinate_eq hx]
    exact hF (h.row x hx)

theorem vanishes (he : Within T E) (F : MvPolynomial ι S.source) :
    MvPolynomial.map S.reduce F ∈ h.reading.relations T ↔
      ∀ᶠ i in U, ∀ z ∈ T i, eval z (MvPolynomial.map (S.read i) F) = 0 := by
  rw [← each]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  change eval (h.coordinate x) _ = 0 ↔ _
  rw [h.coordinate_eq (hx.mono he)]
  exact Scale.mv_test F (h.row x (hx.mono he))

end Bounded

end BoxMoments.Support
