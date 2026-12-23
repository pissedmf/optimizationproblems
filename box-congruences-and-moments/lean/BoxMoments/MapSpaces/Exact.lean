module

public import BoxMoments.MapSpaces.Marks
public import BoxMoments.Families.Rigidity

/-!
# The exact equations at a set of regular marks

Write the defining equations over the ring of functions regular at
all the marks. Base change into the function field tests membership
in the locus. Base change into the residue field tests path rigidity.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.MapSpaces.Exact

open Poles Dimension Jets

variable {k F α A ι J : Type*} [Field k] [Field F] [Algebra k F] [CommRing A]
    {C : Curve k F α} {H : ι → α →₀ ℕ} {m : ℕ} {q : Fin m ↪ α}

structure Setup (C : Curve k F α) (H : ι → α →₀ ℕ) (q : Fin m ↪ α)
    (A : Type*) [CommRing A] where
  φ : A →+* ringAt C q
  avoids : ∀ i p, H i (q p) = 0
  x : ι → F
  bounded : ∀ i, C.bounded (H i) (x i)

variable [Fintype J] (T : Uniformizers C) (W : Frame C H)
    (G : Setup C H q A) (Q : J → MvPolynomial ι A)

abbrev data : CurveData k F α ι where
  curve := C
  R := ringAt C q
  n := W.n
  b i j := ⟨W.b i j,fun p => regular C (H i) (G.avoids i p) (W.basis i j).property⟩
  B := H
  independent := W.independent
  bounded := W.bounded
  m := m
  q := q
  expansion := expansion q T
  orders := order q T
  count := Fintype.card J
  E j := MvPolynomial.map G.φ (Q ((Fintype.equivFin J).symm j))
  a := pack (W.vector G.x)

theorem section_eq (X : ι → F) (hx : ∀ i, C.bounded (H i) (X i)) (i) :
    ((data T W G Q).sections (pack (W.vector X)) i : F) = X i :=
  ((data T W G Q).coe _ i).trans (W.value_eq hx i)

def inclusion (C : Curve k F α) (q : Fin m ↪ α) := (ringAt C q).val.toRingHom

theorem project (w : MvPolynomial ι A) (X : ι → F) (hx : ∀ i, C.bounded (H i) (X i)) :
    inclusion C q (eval₂Hom G.φ ((data T W G Q).sections (pack (W.vector X))) w) =
      eval₂Hom ((inclusion C q).comp G.φ) X w := by
  rw [map_eval₂Hom,show (fun i => inclusion C q ((data T W G Q).sections (pack (W.vector X)) i)) =
    X from funext (section_eq T W G Q X hx)]

theorem image (X : ι → F) (hx : ∀ i, C.bounded (H i) (X i))
    (h : ∀ j, eval₂Hom ((inclusion C q).comp G.φ) X (Q j) = 0) :
    pack (W.vector X) ∈ (data T W G Q).locus := by
  intro j
  let i := (Fintype.equivFin J).symm j
  change eval _ (MvPolynomial.map G.φ (Q i)) = 0
  rw [eval_map]
  apply Subtype.ext
  exact (project T W G Q (Q i) X hx).trans (h i)

theorem free {K : ℕ} (w : MvPolynomial ι A)
    (hn : eval₂Hom ((inclusion C q).comp G.φ) G.x w ≠ 0)
    (h : ∀ p, (C.place (q p)).ord (eval₂Hom ((inclusion C q).comp G.φ) G.x w) ≤ 0)
    (hr : ∀ (b : A →+* k) (x : ι → k), eval₂Hom b x w ≠ 0 → Families.Rigid Q K b x) :
    (data T W G Q).free K := by
  intro p u hu hi he
  let X := (data T W G Q).sections (pack (W.vector G.x))
  let b := residue q T p
  have hh : eval₂Hom (b.comp G.φ) (fun i => b (X i)) w ≠ 0 := by
    rw [← map_eval₂Hom]
    apply nonzero q T p
    · exact (project T W G Q w G.x G.bounded).trans_ne hn
    change (C.place (q p)).ord (inclusion C q (eval₂Hom G.φ X w)) ≤ 0
    rw [show inclusion C q (eval₂Hom G.φ X w) = _ from project T W G Q w G.x G.bounded]
    exact h p
  apply hr _ _ hh u hu hi
  intro j
  have he' := he (Fintype.equivFin J j)
  change eval₂Hom (Polynomial.C.comp b) u
    (MvPolynomial.map G.φ (Q ((Fintype.equivFin J).symm (Fintype.equivFin J j)))) = 0 at he'
  rw [Equiv.symm_apply_apply,eval₂Hom_map_hom] at he'
  exact he'

end BoxMoments.MapSpaces.Exact
