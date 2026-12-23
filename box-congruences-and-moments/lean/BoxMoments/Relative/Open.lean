module

public import BoxMoments.Relative.Prepared
public import BoxMoments.Families.Point

/-!
# A single principal open on the relative power

The open is defined in the affine ring before any resolution. The
centre meets this open. Its complement in the open is dense as soon
as there are two copies.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Relative.Prepared

open Asymptotic Geometry Families LocalHeights Support

variable {ι κ L : Type*} [Fintype κ] [Fintype L]
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V} {r : ℕ}
    {T : Tests ι κ L} (P : Prepared D r T)

omit [Fintype L] in
def entry (a : Fin r × Option L) : P.M.R :=
  match a.2 with
  | none => P.M.A.poly (insertAt D.E.P a.1 D.w)
  | some l => P.M.A.poly (testAt D.E.P T a.1 l)

def denominator : P.M.R := ∏ a, P.entry a

theorem meets : P.denominator ∉ P.M.center := by
  obtain ⟨x,hx,c,h⟩ := P.center
  let z : Tuple V r κ := ⟨fun _ => x,c,fun _ => hx⟩
  intro hh
  have hz : P.M.evaluate z P.denominator = 0 :=
    RingHom.mem_ker.mp (P.M.center_le hx c hh)
  rw [denominator,map_prod] at hz
  apply (prod_ne_zero_iff.mpr _) hz
  rintro ⟨j,_|l⟩ _
  · rw [entry,P.M.evaluate_integer]
    exact (h j).1
  rw [entry,P.M.evaluate_integer]
  exact (h j).2 l

theorem denominator_ne : P.denominator ≠ 0 :=
  fun h => P.meets (h.symm ▸ P.M.center.zero_mem)

omit [Fintype L] in
theorem outside (hr : 2 ≤ r) : ∃ a, P.M.difference a ≠ 0 := by
  obtain ⟨i,h⟩ := P.separates
  let j : Fin r := ⟨0,by omega⟩
  let k : Fin r := ⟨1,by omega⟩
  have hj : j ≠ k := by simp [j,k]
  refine ⟨(j,k,i),sub_ne_zero.mpr ?_⟩
  simpa only [Birational.Presentation.poly,RingHom.comp_apply,map_X] using h.ne hj

theorem off_center (hr : 2 ≤ r) : ∃ f ∈ P.M.center, P.denominator * f ≠ 0 := by
  obtain ⟨a,h⟩ := P.outside hr
  exact ⟨P.M.difference a,Ideal.subset_span ⟨a,rfl⟩,mul_ne_zero P.denominator_ne h⟩

abbrev Active := Localization.Away P.denominator

def includeRing := algebraMap P.M.R P.Active

theorem entry_unit (a : Fin r × Option L) : IsUnit (P.includeRing (P.entry a)) := by
  have h : IsUnit (P.includeRing P.denominator) :=
    IsLocalization.Away.algebraMap_isUnit P.denominator
  change IsUnit (P.includeRing (∏ a, P.entry a)) at h
  rw [map_prod] at h
  exact IsUnit.prod_iff.mp h a (mem_univ _)

theorem evaluation_unit (j : Fin r) (l : L) :
    IsUnit (P.includeRing (P.M.A.poly (testAt D.E.P T j l))) :=
  P.entry_unit (j,some l)

end BoxMoments.Relative.Prepared
