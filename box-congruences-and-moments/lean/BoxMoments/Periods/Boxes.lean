module

public import BoxMoments.Periods.Restore
public import BoxMoments.Patches.Fibres

/-!
# Widths and cardinalities of the two planar sets
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Periods

open Patch

def one (t : Triple) := t.1
def two (t : Triple) := t.2.1
def three (t : Triple) := t.2.2

structure Box (E : Points) (X Y Z : ℕ) : Prop where
  first : Spread E one X
  second : Spread E two Y
  third : Spread E three Z

variable {E : Points} {X Y Z B d : ℕ} {D : Axes} {T : TestList} {P Q : ℤ[X]}

theorem Box.projection (h : Box E X Y Z) (ha : D.a ≠ 0) :
    Spread (E.image D.project) Prod.fst (D.a.natAbs*Y+D.b.natAbs*X) ∧
    Spread (E.image D.project) Prod.snd Z := by
  constructor
  · intro t ht u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    have he : (D.project x).1-(D.project y).1 =
        D.b*(one x-one y)-D.a*(two x-two y) := by
      simp only [Axes.project,Axes.across,one,two,Int.cast_id]
      ring
    rw [he,add_comm]
    apply (Int.natAbs_sub_le _ _).trans_lt
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (h.first x hx y hy).le)
      (Nat.mul_lt_mul_of_pos_left (h.second x hx y hy) (Int.natAbs_pos.mpr ha))
  intro t ht u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  exact h.third x hx y hy

def trackSet (E : Points) (D : Axes) (P Q : ℤ[X]) (s : Finset ℤ) : SiteSet := by
  classical
  exact (s ×ˢ E.image one).filter (Tracks D P Q s E)

theorem tracked {s : Finset ℤ} {z : ℤ × ℤ} (hz : z ∈ trackSet E D P Q s) :
    Tracks D P Q s E z := by
  classical
  exact (mem_filter.mp hz).2

theorem track_size (W : PlanarPiece (E.image D.project) T d) :
    W.nodes.card ≤ (trackSet E D W.P W.Q W.nodes).card := by
  classical
  apply card_le_card_of_surjOn Prod.fst
  intro t ht
  obtain ⟨⟨x,y,w⟩,he,hp⟩ := mem_image.mp (W.point t ht)
  refine ⟨(t,x),?_,rfl⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ht,mem_image.mpr ⟨_,he,rfl⟩⟩,ht,y,w,he,hp⟩

theorem track_width (h : Box E X Y Z) {s : Finset ℤ} (hs : Spread s id B) :
    Spread (trackSet E D P Q s) Prod.fst B ∧ Spread (trackSet E D P Q s) Prod.snd X := by
  refine ⟨hs.pull Prod.fst (fun _ hz => (tracked hz).1),?_⟩
  intro t ht u hu
  obtain ⟨_,_,_,he,_⟩ := tracked ht
  obtain ⟨_,_,_,hf,_⟩ := tracked hu
  exact h.first _ he _ hf

theorem span (h : Box E X Y Z) (ha : D.a ≠ 0)
    (W : PlanarPiece (E.image D.project) T d)
    {M : ℝ} (hm : FibreBound E three M) (hc : M < W.nodes.card) (hd : d < W.nodes.card) :
    Spread W.nodes id (3*(d+1)*Z) := by
  have hp : FibreBound (E.image D.project) Prod.snd M := hm.image D.project (fun _ _ => rfl)
  have hq : FibreBound W.nodes (fun t => W.Q.eval t) M := hp.pull _ W.point W.inj
  have hs : Spread W.nodes (fun t => W.Q.eval t) Z := (h.projection ha).2.pull _ W.point
  exact hs.parameter (hq.moving hc) W.second hd

end BoxMoments.Periods
