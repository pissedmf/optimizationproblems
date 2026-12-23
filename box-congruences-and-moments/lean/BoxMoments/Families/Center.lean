module

public import BoxMoments.Families.Reindex
public import BoxMoments.LocalHeights.Chart

/-!
# The ideal of the relative small diagonal

The equation from any pair of sites is taken over the original
coordinate ring. The quotient identifies with the one-site family.
This computes the kernel as an ideal, without taking radicals.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Families.Model

open Asymptotic Geometry Support LocalHeights

variable {ι κ : Type*} {S : Scale} {V : Fibre S ι} {P : Parameters S}
    {r : ℕ} (M : Model V P r κ)

def difference (a : Differences r ι) :=
  M.A.q (X (site P a.1 a.2.2)) - M.A.q (X (site P a.2.1 a.2.2))

def center : Ideal M.R := Ideal.span (Set.range M.difference)

theorem coordinate (j k : Fin r) (i : ι) :
    Ideal.Quotient.mk M.center (M.A.q (X (site P j i))) =
      Ideal.Quotient.mk M.center (M.A.q (X (site P k i))) :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨(j,k,i),rfl⟩)

variable (A : Model V P 1 κ)

def restrict : M.R →+* A.R := M.reindex A (fun _ => 0)

def sectionAt (b : Fin r) : A.R →+* M.R := A.reindex M (fun _ => b)

theorem onto (b : Fin r) : Function.Surjective (M.restrict A) :=
  (A.retract M (fun _ => b) (fun _ => 0) (fun _ => Subsingleton.elim _ _)).surjective

theorem equal_mod (b : Fin r) (x : M.R) :
    Ideal.Quotient.mk M.center (M.sectionAt A b (M.restrict A x)) =
      Ideal.Quotient.mk M.center x := by
  let q := Ideal.Quotient.mk M.center
  have he : ((q.comp (M.sectionAt A b)).comp (M.restrict A)).comp M.A.q = q.comp M.A.q := by
    apply ringHom_ext
    · intro n
      simp only [RingHom.comp_apply,sectionAt,restrict,reindex_apply,rename_C]
    intro i
    simp only [RingHom.comp_apply,sectionAt,restrict,reindex_X]
    rcases i with a|⟨j,i⟩
    · rfl
    exact M.coordinate b j i
  obtain ⟨f,rfl⟩ := M.A.onto x
  exact DFunLike.congr_fun he f

theorem center_eq (b : Fin r) : M.center = RingHom.ker (M.restrict A) := by
  apply le_antisymm
  · rw [center,Ideal.span_le]
    rintro _ ⟨a,rfl⟩
    change M.restrict A (M.difference a) = 0
    rw [difference,_root_.map_sub,restrict,reindex_X,reindex_X,sub_eq_zero]
    rfl
  intro x hx
  rw [RingHom.mem_ker] at hx
  rw [← Ideal.Quotient.eq_zero_iff_mem,← M.equal_mod A b,hx,map_zero,map_zero]

include A in
theorem prime_center (b : Fin r) : M.center.IsPrime := by
  rw [M.center_eq A b]
  exact RingHom.ker_isPrime _

def quotient (b : Fin r) : (M.R ⧸ M.center) ≃+* A.R :=
  (Ideal.quotEquivOfEq (M.center_eq A b)).trans
    (RingHom.quotientKerEquivOfSurjective (M.onto A b))

end BoxMoments.Families.Model
