module

public import BoxMoments.Families.Diagonal

/-!
# Maps between the affine powers

A map of the site indices can repeat or forget copies. Its pullback
on the total coordinate rings respects every rational relation,
including relations among the shared parameters.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Families.Model

open Asymptotic Geometry Support LocalHeights

variable {ι κ : Type*} {S : Scale} {V : Fibre S ι} {P : Parameters S}
    {r s t : ℕ} (M : Model V P r κ) (N : Model V P s κ)

def change (P : Parameters S) (u : Fin r → Fin s) : P.Variables r ι κ → P.Variables s ι κ :=
  Sum.map id (Prod.map u id)

theorem respects (u : Fin r → Fin s) :
    RingHom.ker M.A.q ≤ RingHom.ker (N.A.q.comp (rename (change P u)).toRingHom) := by
  intro f hf
  rw [M.kernel,mem] at hf
  change N.A.q (rename (change P u) f) = 0
  rw [N.vanishes,mem]
  intro y
  rw [read,eval₂Hom_rename]
  have he : tuple P y.x y.c ∘ change P u =
      tuple P (fun i => y.x (u i)) y.c := by
    funext a
    cases a <;> rfl
  rw [he]
  exact hf ⟨fun i => y.x (u i),y.c,fun i => y.site (u i)⟩

def reindex (u : Fin r → Fin s) : M.R →+* N.R :=
  RingHom.liftOfSurjective M.A.q M.A.onto ⟨_,M.respects N u⟩

theorem reindex_apply (u : Fin r → Fin s) (p) :
    M.reindex N u (M.A.q p) = N.A.q (rename (change P u) p) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

theorem reindex_X (u : Fin r → Fin s) (i) :
    M.reindex N u (M.A.q (X i)) = N.A.q (X (change P u i)) := by
  rw [reindex_apply,rename_X]

theorem retract (u : Fin r → Fin s) (v : Fin s → Fin r) (h : Function.LeftInverse v u) :
    Function.LeftInverse (N.reindex M v) (M.reindex N u) := by
  intro x
  obtain ⟨p,rfl⟩ := M.A.onto x
  have he : change P v ∘ change P u =
      (id : P.Variables r ι κ → P.Variables r ι κ) := by
    funext i
    rcases i with a|⟨j,i⟩
    · rfl
    change Sum.inr (v (u j),i) = Sum.inr (j,i)
    rw [h j]
  rw [reindex_apply,reindex_apply,rename_rename,he,rename_id]
  rfl

end BoxMoments.Families.Model
