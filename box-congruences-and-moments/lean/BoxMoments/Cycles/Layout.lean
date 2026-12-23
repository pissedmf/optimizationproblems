module

public import BoxMoments.Reductions.Profiles
public import BoxMoments.Triples.Exchange
public import BoxMoments.Cycles.Two

/-!
# An ordering of the lists at the selected central edge

Lists i,j contribute at the central prime. List k is opposite
that edge. The indexing of the original moment stays unchanged.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Cycles

open Finset Triples Adelic Reductions

structure Layout where
  i : Index
  j : Index
  k : Index
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Layout

variable (D : Layout) {q : ℕ} {c : Index → ZMod q}
  {E : Finset Point} {s : Index → Finset ℤ} {w : Index → ℤ → ℂ}

def turn : Layout := ⟨D.j,D.k,D.i,D.jk,D.ij.symm,D.ik.symm⟩

def flip : Layout := ⟨D.j,D.i,D.k,D.ij.symm,D.jk,D.ik⟩

theorem pair : others D.k = {D.i,D.j} := by
  ext l
  rcases exhausted _ _ _ D.ij D.ik D.jk l with rfl|rfl|rfl <;>
    simp [other_mem,D.ik,D.jk,D.ik.symm,D.jk.symm]

theorem prod {R : Type*} [CommMonoid R] (f : Index → R) :
    ∏ i, f i = f D.i * f D.j * f D.k := prod_three D.ij D.pair f

def tuple (x : Point) : Periods.Triple := (x D.i,x D.j,x D.k)

theorem injective : Function.Injective D.tuple := by
  intro x y he
  obtain ⟨hi,hjk⟩ := Prod.mk.inj he
  obtain ⟨hj,hk⟩ := Prod.mk.inj hjk
  exact group_inj D.ij D.pair (Prod.ext (Prod.ext hi hj) hk)

theorem total (c : Index → ZMod q) (x : Point) :
    part c univ x = Grid.target (c D.i) (c D.j) (c D.k) (D.tuple x) := by
  rw [split_sum c D.k,split_pair D.ij D.pair]
  rfl

theorem weight (w : Index → ℤ → ℂ) (x : Point) :
    tensor w x = pairWeight (w D.i) (pairWeight (w D.j) (w D.k)) (D.tuple x) := by
  rw [tensor,D.prod,mul_assoc]
  rfl

theorem subset (he : E ⊆ box s) : E.image D.tuple ⊆ s D.i ×ˢ (s D.j ×ˢ s D.k) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hu := mem_box.mp (he hx)
  exact mem_product.mpr ⟨hu _,mem_product.mpr ⟨hu _,hu _⟩⟩

theorem project [NeZero q] (E : Finset Point) (c : Index → ZMod q) (w : Index → ℤ → ℂ) :
    profNorm E (part c univ) (tensor w) ≤
      profNorm (E.image D.tuple) (Grid.target (c D.i) (c D.j) (c D.k))
        (pairWeight (w D.i) (pairWeight (w D.j) (w D.k))) := by
  apply profNorm_push (g := D.tuple) (fun _ hx => mem_image_of_mem _ hx)
    (fun x _ => D.total c x)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have ht : fibre E D.tuple (D.tuple x) = {x} := by
    ext u
    simp only [fibre,mem_filter,D.injective.eq_iff,mem_singleton]
    exact and_iff_right_of_imp (fun h => h.symm ▸ hx)
  rw [ht,sum_singleton,D.weight]

end Layout

end BoxMoments.Cycles
