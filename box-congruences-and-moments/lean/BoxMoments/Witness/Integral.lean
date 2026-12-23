module

public import BoxMoments.Witness.Generators

/-!
# Integral evaluations on the good reduction open
-/

@[expose] public section

noncomputable section

open MvPolynomial Polynomial

namespace BoxMoments.Witness

open Systems

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K p q : ℕ}
  {c : Entries Λ → ℤ} {x : ι → ℤ}

def specialize (c : Entries Λ → ℤ) (x : ι → ℤ) : Base Λ →+* ℤ :=
  MvPolynomial.eval (Sum.elim c x)

omit [Fintype ι] in
theorem at_point {R : Type*} [CommRing R] (c : Entries Λ → ℤ) (x : ι → ℤ)
    (i : ι) : point ((Int.castRingHom R).comp (specialize c x)) i = (x i : R) := by
  simp [point,specialize]

theorem at_eqn {R : Type*} [CommRing R] (c : Entries Λ → ℤ) (x : ι → ℤ)
    (j : Λ) (u : ι → R[X]) :
    eqn ((Int.castRingHom R).comp (specialize c x)) j u = evaluate Λ c j u := by
  simp [eqn,coeff,specialize,evaluate,linear]

/-- Every good prime gives a witness which is a unit there. -/
theorem unit [Fact p.Prime] (h : Rigid Λ q K c x) (hp : p ∣ q) :
    ∃ b ∈ tests Λ K, ¬p ∣ (specialize c x b).natAbs := by
  let L := AlgebraicClosure (ZMod p)
  let φ := (Int.castRingHom L).comp (specialize c x)
  have hn : ¬Admits φ K := by
    rintro ⟨a,ha,j,hj⟩
    apply hj
    apply (Path.paths_constant _ j.1).mp _ j.2
    apply h p hp _ (Path.paths_degree a)
    · intro i
      rw [← coeff_zero_eq_eval_zero,show 0 = (0 : Fin (K+1)).val from rfl,Path.paths_coeff,
        ha.initial]
      exact at_point c x i
    · intro e
      rw [← at_eqn c x]
      exact ha.roots e
  obtain ⟨b,hb,he⟩ := criterion.mp hn
  refine ⟨b,hb,fun hd => he ?_⟩
  obtain ⟨d,h⟩ := Int.natCast_dvd.mpr hd
  change ((specialize c x b : ℤ) : L) = _
  rw [h,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero L p,zero_mul]

end BoxMoments.Witness
