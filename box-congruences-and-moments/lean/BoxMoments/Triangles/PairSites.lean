module

public import BoxMoments.Triangles.Rotate

/-!
# The two planar sets for a short edge
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Periods.Triangle

open Patch

variable {T : Triangle} {X Y Z d B : ℕ} {E : Points} {M : ℝ}

def xy (s : Triple) := (one s,two s)

abbrev First (T : Triangle) (E : Points) (d : ℕ) :=
  PlanarPiece (E.image xy) [(T.center.plain,T.M)] d

theorem Sites.pair (h : T.Sites E X Y Z) :
    (E.image xy).card = E.card ∧
    Spread (E.image xy) Prod.fst X ∧ Spread (E.image xy) Prod.snd Y ∧
    Batch T.M 2 (E.image xy) [(T.center.plain,T.M)] := by
  refine ⟨card_image_of_injOn (fun _ hx _ hy he =>
    h.determine hx hy (congrArg (@Prod.fst ℤ ℤ) he) (congrArg (@Prod.snd ℤ ℤ) he)),
    Spread.image_of_eq h.box.first xy (fun _ => rfl),
    Spread.image_of_eq h.box.second xy (fun _ => rfl),Good.single ?_ (by decide)⟩
  apply T.center.plain_good
  intro z hz
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
  exact (h.solves s hs).1

variable (W : T.First E d)

theorem primary : T.center.Solves W.P W.Q := by
  have h := W.equations
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,identity_dvd,Edge.at_plain] at h
  exact h

theorem first_moving (h : Light E M) (hc : M < W.nodes.card) :
    0 < W.P.natDegree ∧ 0 < W.Q.natDegree := by
  have h₁ : FibreBound (E.image xy) Prod.fst M := h.x.image xy (fun _ _ => rfl)
  have h₂ : FibreBound (E.image xy) Prod.snd M := h.y.image xy (fun _ _ => rfl)
  exact ⟨FibreBound.moving (P := W.P) (h₁.pull _ W.point W.inj) hc,
    FibreBound.moving (P := W.Q) (h₂.pull _ W.point W.inj) hc⟩

def above : SiteSet :=
  (W.nodes ×ˢ E.image three).filter fun z => (W.P.eval z.1,W.Q.eval z.1,z.2) ∈ E

theorem mem_above {z : ℤ × ℤ} (hz : z ∈ above W) :
    z.1 ∈ W.nodes ∧ (W.P.eval z.1,W.Q.eval z.1,z.2) ∈ E :=
  ⟨(mem_product.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩

theorem above_size : W.nodes.card ≤ (above W).card := by
  apply card_le_card_of_surjOn Prod.fst
  intro t ht
  obtain ⟨⟨x,y,z⟩,he,hp⟩ := mem_image.mp (W.point t ht)
  change (x,y) = (W.P.eval t,W.Q.eval t) at hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  exact ⟨(t,z),mem_filter.mpr ⟨mem_product.mpr ⟨ht,mem_image.mpr ⟨_,he,rfl⟩⟩,he⟩,rfl⟩

def secondary : TestList := [(T.left.overLine W.P,T.L),(T.right.overLine W.Q,T.R)]

theorem above_batch (h : T.Sites E X Y Z) (hd : 1 ≤ d) :
    Batch (T.L*T.R) (2*d) (above W) (secondary W) := by
  refine Good.pair (T.left.line_good hd W.first ?_) (T.right.line_good hd W.second ?_)
    T.hl T.hr T.lr (by omega)
  · exact fun _ hz => (h.solves _ (mem_above W hz).2).2.1
  exact fun _ hz => (h.solves _ (mem_above W hz).2).2.2

theorem above_box (h : T.Sites E X Y Z) (hb : Spread W.nodes id B) :
    Spread (above W) Prod.fst B ∧ Spread (above W) Prod.snd Z :=
  ⟨hb.pull _ (fun _ hz => (mem_above W hz).1), fun _ hz _ hu =>
    h.box.third _ (mem_above W hz).2 _ (mem_above W hu).2⟩

end BoxMoments.Periods.Triangle
