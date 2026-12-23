module

public import BoxMoments.Surface.Principal

/-!
# The real divisor presentation

Use the boundary primes and the height-one primes of the affine
coordinate ring as generators. Modulo principal divisors, every vector
has a unique representative on the strict boundary. It suffices to
take nonzero affine polynomials for the relations, since any rational
function is a ratio of two such polynomials.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Surface.Boundary

abbrev Divisors := Coordinates × (Horizontal →₀ ℝ)

def principal {f : Affine} (hf : f ≠ 0) : Divisors :=
  (fun A => (order f A:ℝ),Horizontal.part hf)

def relations : Submodule ℝ Divisors :=
  Submodule.span ℝ {d | ∃ (f : Affine) (hf : f ≠ 0), d = principal hf}

def projection : Divisors →ₗ[ℝ] Coordinates :=
  LinearMap.fst _ _ _ + move.comp (LinearMap.snd _ _ _)

theorem project (x : Coordinates) (y : Horizontal →₀ ℝ) :
    projection (x,y) = x + move y := rfl

theorem project_principal {f : Affine} (hf : f ≠ 0) : projection (principal hf) = 0 := by
  rw [principal,project,factor]
  funext A
  rw [Pi.add_apply,ord_eq,neg_add_cancel]
  rfl

theorem generator_relation (P : Horizontal) :
    (-move (Finsupp.single P 1),Finsupp.single P 1) ∈ relations := by
  apply Submodule.subset_span
  refine ⟨_,P.prime.ne_zero,?_⟩
  rw [principal,Horizontal.part_generator,move,Finsupp.linearCombination_single,one_smul]
  exact Prod.ext (funext fun A => (ord_eq _ A).symm) rfl

def eliminate : (Horizontal →₀ ℝ) →ₗ[ℝ] Divisors :=
  (-move).prod LinearMap.id

theorem elimination (y : Horizontal →₀ ℝ) : eliminate y ∈ relations := by
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact relations.zero_mem
  | add a b ha hb => rw [map_add]; exact relations.add_mem ha hb
  | single P c =>
    have he : Finsupp.single P c = c • Finsupp.single P (1:ℝ) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul]
    exact relations.smul_mem c (generator_relation P)

theorem kernel : LinearMap.ker projection = relations := by
  apply le_antisymm
  · rintro ⟨x,y⟩ h
    rw [LinearMap.mem_ker,project,add_eq_zero_iff_eq_neg] at h
    rw [h]
    exact elimination y
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  exact LinearMap.mem_ker.mpr (project_principal hf)

theorem onto : Function.Surjective projection := by
  intro x
  exact ⟨(x,0),by rw [project,map_zero,add_zero]⟩

def quotient : (Divisors ⧸ relations) ≃ₗ[ℝ] Coordinates :=
  (Submodule.quotEquivOfEq _ _ kernel.symm).trans (projection.quotKerEquivOfSurjective onto)

theorem quotient_mk (x : Divisors) :
    quotient (Submodule.Quotient.mk x) = projection x := rfl

end BoxMoments.Surface.Boundary
