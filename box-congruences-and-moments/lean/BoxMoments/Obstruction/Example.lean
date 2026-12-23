module

public import BoxMoments.Obstruction.Conclusion

/-!
# The local leading term at level four

Two positive-degree polynomials solve the congruence coefficientwise.
The sum of the valuations of their leading coefficients is only two.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Polynomial

theorem local_example {p : ℕ} (hp : p.Prime) :
    ∃ U V : ℤ[X], U.natDegree = 1 ∧ V.natDegree = 1 ∧
      (p:ℤ[X])^4 ∣ U - V - (p:ℤ[X])^2*U*V ∧
      padicValInt p U.leadingCoeff + padicValInt p V.leadingCoeff = 2 := by
  have hd : (C (p:ℤ)*X).natDegree = 1 := natDegree_C_mul_X _ (by exact_mod_cast hp.ne_zero)
  refine ⟨C (p:ℤ)*X,C (p:ℤ)*X,hd,hd,⟨-X^2,?_⟩,?_⟩
  · simp only [map_natCast]
    ring
  simp only [leadingCoeff_C_mul_X,padicValInt.self hp.one_lt]

end BoxMoments.Obstruction
