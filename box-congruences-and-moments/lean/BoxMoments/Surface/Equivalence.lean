module

public import BoxMoments.Surface.Quotient
public import BoxMoments.Surface.Primes

/-!
# Numerical equivalence in the divisor presentation

Real linear equivalence and numerical equivalence coincide for these
divisors. A class in the closed cone has an effective representative
supported on the eleven boundary components.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Surface.Boundary

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Tower E F}

namespace Classes

variable (G : Classes B)

def classOf : Divisors →ₗ[ℝ] F :=
  B.strict.comp (LinearMap.fst _ _ _) +
    (Finsupp.linearCombination ℝ G.horizontal).comp (LinearMap.snd _ _ _)

theorem identify (d : Divisors) : G.classOf d = B.strict (projection d) := by
  have hh (y : Horizontal →₀ ℝ) :
      Finsupp.linearCombination ℝ G.horizontal y = B.strict (move y) := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,ha,hb,map_add,map_add]
    | single P c =>
      rw [move,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
        map_smul,G.horizontal_eq]
  rcases d with ⟨x,y⟩
  change B.strict x + Finsupp.linearCombination ℝ G.horizontal y = _
  rw [hh,project,map_add]

theorem kernel_eq : LinearMap.ker G.classOf = relations := by
  rw [← kernel]
  ext d
  rw [LinearMap.mem_ker,LinearMap.mem_ker,G.identify,map_eq_zero_iff _ B.injective]

theorem equivalent (d e : Divisors) : G.classOf d = G.classOf e ↔ d - e ∈ relations := by
  rw [← G.kernel_eq,LinearMap.mem_ker,map_sub,sub_eq_zero]

def numerical : (Divisors ⧸ relations) ≃ₗ[ℝ] F :=
  quotient.trans G.equivalence.toLinearEquiv

theorem numerical_mk (d : Divisors) :
    G.numerical (Submodule.Quotient.mk d) = G.classOf d :=
  (G.identify d).symm

theorem representative (v : F) :
    v ∈ Sections.cone G.primes ↔ ∃ a : Coordinates, 0 ≤ a ∧ G.classOf (a,0) = v := by
  obtain ⟨b,rfl⟩ := G.surjective v
  rw [G.orthant]
  constructor
  · exact fun h => ⟨b,h,by rw [G.identify,project,map_zero,add_zero]⟩
  rintro ⟨a,ha,he⟩
  rw [G.identify,project,map_zero,add_zero] at he
  exact B.injective he ▸ ha

end Classes

end BoxMoments.Surface.Boundary
