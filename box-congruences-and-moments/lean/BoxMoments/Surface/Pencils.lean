module

public import BoxMoments.Surface.Jacobian
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Local resolution of the four pencils

At infinity at most two base lines pass through a point. At a double
intersection first blow up (w,u,v). On the u-chart the only remaining
base ideal is the pair (w/u,v/u), up to the exceptional factor. The
v-chart is obtained by exchanging the two labelled pencils.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Surface.Boundary

theorem at_most_two (x : Fin 4 → ℂ) (h : ∑ i, x i = 0) (hn : ∃ i, x i ≠ 0) :
    (univ.filter fun i => x i = 0).card ≤ 2 := by
  classical
  obtain ⟨i,hi⟩ := hn
  have hj : ∃ j, j ≠ i ∧ x j ≠ 0 := by
    by_contra! he
    rw [sum_eq_single i (fun j _ h => he j h) (by simp)] at h
    exact hi h
  obtain ⟨j,hne,hj⟩ := hj
  have hs : (univ.filter fun i => x i = 0) ⊆ (univ.erase i).erase j := by
    intro k hk
    have hx := (mem_filter.mp hk).2
    exact mem_erase.mpr ⟨fun e => hj (e ▸ hx),mem_erase.mpr ⟨fun e => hi (e ▸ hx),mem_univ _⟩⟩
  apply le_trans (card_le_card hs)
  rw [card_erase_of_mem (by simp [hne]),card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

section
variable {S : Type*} [CommRing S]

def base (x y : S) := Ideal.span {x,y}

theorem first (x a : S) : base x (x*a) = Ideal.span {x} := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (by simp))
  rintro _ (rfl|h)
  · exact Ideal.subset_span (by simp)
  obtain rfl := Set.mem_singleton_iff.mp h
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

theorem second (x a : S) : base (x*a) x = Ideal.span {x} := by
  rw [base,Set.pair_comm,← base,first]

theorem point_chart (w u v : S) :
    base w (w*u) = Ideal.span {w} ∧ base w (w*v) = Ideal.span {w} :=
  ⟨first _ _,first _ _⟩

theorem residual (u a b : S) :
    base (u*a) u = Ideal.span {u} ∧ base (u*a) (u*b) = Ideal.span {u} * base a b := by
  refine ⟨second _ _,?_⟩
  rw [base,base,Ideal.span_mul_span]
  simp [Set.image_insert_eq]

theorem finish_left (u a b : S) :
    base (u*a) u = Ideal.span {u} ∧ base (u*a) (u*(a*b)) = Ideal.span {u*a} := by
  rw [← mul_assoc]
  exact ⟨second _ _,first _ _⟩

theorem finish_right (u a b : S) :
    base (u*(b*a)) u = Ideal.span {u} ∧ base (u*(b*a)) (u*b) = Ideal.span {u*b} := by
  refine ⟨second _ _,?_⟩
  rw [← mul_assoc]
  exact second _ _

end

def crossings (w : Affine) : Prop := ∃ S : Finset (Fin 3), w = ∏ i ∈ S, X i

theorem boundary_parameters :
    crossings (X 0) ∧ crossings (X 0*X 1) ∧ crossings (X 0*(X 1*X 2)) := by
  refine ⟨⟨{0},by simp⟩,⟨{0,1},by simp⟩,⟨univ,?_⟩⟩
  rw [Fin.prod_univ_three,mul_assoc]

end BoxMoments.Surface.Boundary
