module

public import BoxMoments.Relative.Points
public import BoxMoments.PathGeometry.Gain

/-!
# The open of the polynomial witness ideals

A path solution forces each row to vanish at its constant term.
Consequently the common evaluation open misses the base locus of the
witnesses. The argument holds over an arbitrary commutative ring.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Relative

open Systems Witness

variable {ι L : Type*} [Fintype ι] [CommRing L] {Λ : Finset (ι → ℕ)} {K : ℕ}

def row (c : Entries Λ → L) (x : ι → L) (j : Λ) :=
  ∑ e, c (j,e) * monomials Λ x e

theorem constant_term {φ : Witness.Base Λ →+* L} {a : Path.Slots ι K → L}
    (ha : Solution φ a) (j : Λ) :
    row (coeff φ) (point φ) j = 0 := by
  have he := congrArg (Polynomial.eval 0) (ha.roots j)
  have hi (i : ι) : (Path.paths a i).eval 0 = point φ i := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,
      show 0 = (0 : Fin (K+1)).val from rfl,Path.paths_coeff,ha.initial]
  simpa [row,eqn,monomials,Polynomial.eval_prod,Polynomial.eval_finsetSum,hi] using he

theorem origin {φ : Witness.Base Λ →+* L} (h : Admits φ K) (j : Λ) :
    row (coeff φ) (point φ) j = 0 := by
  obtain ⟨a,ha,_⟩ := h
  exact constant_term ha j

def original (j : Λ) : Witness.Base Λ :=
  row (coeff (RingHom.id _)) (point (RingHom.id _)) j

theorem maps_row (φ : Witness.Base Λ →+* L) (j : Λ) :
    φ (original j) = row (coeff φ) (point φ) j := by
  simp [original,row,coeff,point,monomials,map_sum,map_prod]

universe u

private theorem integral_member {R : Type u} [CommRing R] (I : Ideal R) (x : R)
    (h : ∀ (A : Type u) [CommRing A] (φ : R →+* A), I ≤ RingHom.ker φ → φ x = 0) :
    x ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply h
  intro y hy
  exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hy)

/-- The constant coefficient belongs to every contracted ideal.
Passing to the radical or to a field is unnecessary. -/
theorem row_mem (j : Λ) (K : ℕ) : original j ∈ obstruction Λ K := by
  rw [obstruction,Ideal.mem_iInf]
  intro s
  change MvPolynomial.C (original j) ∈ ideal Λ s
  apply integral_member
  intro A _ q hq
  change q.comp MvPolynomial.C (original j) = 0
  rw [maps_row]
  exact constant_term ((contains_iff q s).mp hq).1 j

theorem row_span (φ : Witness.Base Λ →+* L) (j : Λ) (K : ℕ) :
    row (coeff φ) (point φ) j ∈
      Ideal.span (Set.range fun b : ↥(Witness.tests Λ K) => φ b.val) := by
  rw [← maps_row]
  have h := row_mem j K
  rw [← generates] at h
  have he : Set.range (fun b : ↥(Witness.tests Λ K) => φ b.val) =
      φ '' (Witness.tests Λ K : Set (Witness.Base Λ)) := by
    ext x
    simp
  rw [he,← Ideal.map_span]
  exact Ideal.mem_map_of_mem φ h

theorem witness {φ : Witness.Base Λ →+* L} {j : Λ}
    (h : row (coeff φ) (point φ) j ≠ 0) (K : ℕ) :
    ∃ b ∈ Witness.tests Λ K, φ b ≠ 0 := by
  by_contra! hn
  have he : Ideal.span (Set.range fun b : ↥(Witness.tests Λ K) => φ b.val) ≤ ⊥ := by
    rw [Ideal.span_le,Set.range_subset_iff]
    exact fun b => Ideal.mem_bot.mpr (hn b b.property)
  exact h (Ideal.mem_bot.mp (he (row_span φ j K)))

theorem test_row (hz : (0 : ι → ℕ) ∈ Λ) (c : Entries Λ → L) (x : ι → L) (j : Λ) :
    ∑ k, MvPolynomial.eval₂Hom (Int.castRingHom L) x ((Systems.tests Λ hz).b j k) * c k =
      row c x j := by
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ _)]
  · simp only [Systems.tests,ite_true,monomials,map_prod,map_pow,MvPolynomial.eval₂Hom_X',row]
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
