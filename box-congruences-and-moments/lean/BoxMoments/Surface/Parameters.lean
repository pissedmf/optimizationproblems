module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Interpolating algebraically independent points in the plane

The two distinguished marks are normalized before counting parameters.
This makes the bound exact even when only two points are prescribed.
-/

@[expose] public section

noncomputable section

open Finset Polynomial Algebra

namespace BoxMoments.Surface

variable {K L ι κ : Type} [Field K] [Field L] [Algebra K L] [Fintype ι] [Fintype κ]

/-- A family of polynomial expressions in k parameters contains at most
k algebraically independent members. -/
theorem count {x : ι → L} (hx : AlgebraicIndependent K x) (u : κ → L)
    (hu : ∀ i, x i ∈ adjoin K (Set.range u)) : Fintype.card ι ≤ Fintype.card κ := by
  rw [adjoin_range_eq_range_aeval] at hu
  choose v hv using hu
  have h : AlgebraicIndependent K v :=
    .of_comp (MvPolynomial.aeval u) (by rwa [show ⇑(MvPolynomial.aeval (R := K) u) ∘ v = x from
      funext hv])
  have hc := h.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype,Cardinal.mk_fintype,
    Cardinal.lift_natCast] at hc
  exact_mod_cast hc

theorem eval_mem {P : L[X]} {A : Subalgebra K L} {t : L}
    (hc : ∀ i, i ≤ P.natDegree → P.coeff i ∈ A) (ht : t ∈ A) :
    P.eval t ∈ A := by
  rw [eval_eq_sum_range]
  exact A.sum_mem fun i hi => A.mul_mem (hc i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (A.pow_mem ht i)

theorem normalized (P Q : L[X]) (t : ι → L)
    (hx : AlgebraicIndependent K (Sum.elim (fun i => P.eval (t i)) (fun i => Q.eval (t i))))
    (i j : ι) (hij : i ≠ j) (hi : t i = 0) (hj : t j = 1) :
    Fintype.card ι ≤ P.natDegree + Q.natDegree := by
  classical
  let S := (univ.erase i).erase j
  let u : (Fin (P.natDegree+1) ⊕ Fin (Q.natDegree+1)) ⊕ S → L :=
    Sum.elim (Sum.elim (fun a => P.coeff a) (fun a => Q.coeff a)) (fun a => t a)
  let A := adjoin K (Set.range u)
  have hm (k) : t k ∈ A := by
    by_cases hki : k = i
    · rw [hki,hi]; exact A.zero_mem
    by_cases hkj : k = j
    · rw [hkj,hj]; exact A.one_mem
    exact subset_adjoin ⟨Sum.inr ⟨k,by simp [S,hki,hkj]⟩,rfl⟩
  have h := count hx u (by
    rintro (k|k)
    · exact eval_mem (P := P) (fun m h => subset_adjoin
        ⟨Sum.inl (Sum.inl ⟨m,by omega⟩),rfl⟩) (hm k)
    · exact eval_mem (P := Q) (fun m h => subset_adjoin
        ⟨Sum.inl (Sum.inr ⟨m,by omega⟩),rfl⟩) (hm k))
  have hs : S.card = Fintype.card ι - 1 - 1 := by
    rw [show S = _ from rfl, card_erase_of_mem (by simp [hij.symm]),
      card_erase_of_mem (mem_univ i),card_univ]
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,hs] at h
  have ht : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i,j,hij⟩
  omega

end BoxMoments.Surface
