import BoxMoments.Relative.Points
import BoxMoments.PathGeometry.Gain

/-!
# The open of the polynomial witness ideals

A path solution forces each row to vanish at its constant term.
Consequently the common evaluation open misses the base locus of the
witnesses. The argument holds over an arbitrary field.
-/

noncomputable section

open Finset

namespace BoxMoments.Relative

open Systems Witness

variable {ι L : Type*} [Fintype ι] [Field L] {Λ : Finset (ι → ℕ)} {K : ℕ}

def row (c : Entries Λ → L) (x : ι → L) (j : Λ) :=
  ∑ e, c (j,e) * monomials Λ x e

theorem origin {φ : Witness.Base Λ →+* L} (h : Admits φ K) (j : Λ) :
    row (coeff φ) (point φ) j = 0 := by
  obtain ⟨a,ha,_⟩ := h
  have he := congrArg (Polynomial.eval 0) (ha.roots j)
  have hi (i : ι) : (Path.paths a i).eval 0 = point φ i := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,
      show 0 = (0 : Fin (K+1)).val from rfl,Path.paths_coeff,ha.initial]
  simpa [row,eqn,monomials,Polynomial.eval_prod,Polynomial.eval_finsetSum,hi] using he

theorem witness {φ : Witness.Base Λ →+* L} {j : Λ}
    (h : row (coeff φ) (point φ) j ≠ 0) (K : ℕ) :
    ∃ b ∈ Witness.tests Λ K, φ b ≠ 0 := by
  let a := algebraMap L (AlgebraicClosure L)
  have hn : ¬Admits (a.comp φ) K := by
    intro hh
    apply h
    apply a.injective
    rw [_root_.map_zero]
    simpa [row,monomials,point,coeff,map_sum,map_prod] using origin hh j
  obtain ⟨b,hb,he⟩ := criterion.mp hn
  exact ⟨b,hb,fun e => he (by rw [RingHom.comp_apply,e,_root_.map_zero])⟩

theorem test_row (hz : (0 : ι → ℕ) ∈ Λ) (c : Entries Λ → L) (x : ι → L) (j : Λ) :
    ∑ k, MvPolynomial.eval₂Hom (Int.castRingHom L) x ((Systems.tests Λ hz).b j k) * c k =
      row c x j := by
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ _)]
  · simp only [Systems.tests,if_true,monomials,map_prod,map_pow,MvPolynomial.eval₂Hom_X',row]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  intro k _ hk
  simp [Systems.tests,hk]

theorem active (hz : (0 : ι → ℕ) ∈ Λ) (c : Entries Λ → L) (x : ι → L)
    (K : ℕ) (j : Λ) (h : ∑ k, MvPolynomial.eval₂Hom (Int.castRingHom L) x
      ((Systems.tests Λ hz).b j k) * c k ≠ 0) :
    ∃ b ∈ Witness.tests Λ K, MvPolynomial.eval₂Hom (Int.castRingHom L) (Sum.elim c x) b ≠ 0 := by
  rw [test_row] at h
  apply witness (j := j)
  let f := MvPolynomial.eval₂Hom (Int.castRingHom L) (Sum.elim c x)
  have hc : coeff f = c := funext fun i => by simp [coeff,f]
  have hx : point f = x := funext fun i => by simp [point,f]
  change row (coeff f) (point f) j ≠ 0
  rwa [hc,hx]

end BoxMoments.Relative
