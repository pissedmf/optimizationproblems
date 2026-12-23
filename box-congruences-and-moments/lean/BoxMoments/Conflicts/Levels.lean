import BoxMoments.Conflicts.Powers

/-!
# Local conductor levels and the exact loss of digits

Only the two endpoint orders reach a given prime, so the distance
from the top level to the next strictly smaller one is the whole level.
-/

noncomputable section

namespace BoxMoments.Conflicts

open Finset Triples Adelic Cycles

structure Edge (D : Layout) {q : ℕ} (c : Index → ZMod q) (p a : ℕ) : Prop where
  prime : p.Prime
  pos : 0 < a
  total : q.factorization p = a
  i : levels c p D.i = a
  j : levels c p D.j = a
  k : levels c p D.k = 0

variable {N : Powers} {D : Layout} {q p a : ℕ} {c : Index → ZMod q}

theorem Powers.factors (N : Powers) : N.Q.primeFactors = {N.p,N.s,N.r} := by
  rw [Q,Nat.primeFactors_mul (Nat.mul_pos N.posM N.posL).ne' N.posR.ne',
    Nat.primeFactors_mul N.posM.ne' N.posL.ne',M,L,R,
    Nat.primeFactors_prime_pow N.ha.ne' N.hp,Nat.primeFactors_prime_pow N.hb.ne' N.hs,
    Nat.primeFactors_prime_pow N.hd.ne' N.hr]
  ext l
  simp

theorem Powers.Orders.edge (h : N.Orders D (indices c)) (he : q = N.Q) :
    Edge D c N.p N.a := by
  have hm : N.M.factorization N.p = N.a := by
    rw [M,Nat.factorization_pow,Finsupp.smul_apply,N.hp.factorization_self,smul_eq_mul,mul_one]
  have hl : N.L.factorization N.p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (N.hp.coprime_iff_not_dvd.mp (N.copPS.pow_right _))
  have hr : N.R.factorization N.p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (N.hp.coprime_iff_not_dvd.mp (N.copPR.pow_right _))
  refine ⟨N.hp,N.ha,?_,?_,?_,?_⟩
  · rw [he,Q,Nat.factorization_mul (Nat.mul_pos N.posM N.posL).ne' N.posR.ne',
      Nat.factorization_mul N.posM.ne' N.posL.ne',Finsupp.add_apply,Finsupp.add_apply,hm,hl,hr,add_zero,add_zero]
  · change (indices c D.i).factorization N.p = _
    rw [h.i,Nat.factorization_mul N.posM.ne' N.posL.ne',Finsupp.add_apply,hm,hl,add_zero]
  · change (indices c D.j).factorization N.p = _
    rw [h.j,Nat.factorization_mul N.posM.ne' N.posR.ne',Finsupp.add_apply,hm,hr,add_zero]
  change (indices c D.k).factorization N.p = _
  rw [h.k,Nat.factorization_mul N.posL.ne' N.posR.ne',Finsupp.add_apply,hl,hr]

theorem Powers.Orders.right (h : N.Orders D (indices c)) (he : q = N.Q) :
    Edge D.turn c N.r N.d :=
  h.turn.edge (he.trans N.turn_Q.symm)

theorem Powers.Orders.left (h : N.Orders D (indices c)) (he : q = N.Q) :
    Edge D.flip.turn c N.s N.b :=
  h.flip.right (he.trans N.flip_Q.symm)

namespace Edge

variable (h : Edge D c p a)
include h

theorem high : highest (levels c p) = a := by
  apply Nat.le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rcases exhausted _ _ _ D.ij D.ik D.jk i with rfl|rfl|rfl
    · exact h.i.le
    · exact h.j.le
    exact h.k.trans_le (Nat.zero_le _)
  exact h.i.ge.trans (le_sup (mem_univ _))

theorem cost (t : ℕ) :
    deficit (levels c p) t = a - max t (2*(a-t)) := by
  have he : below univ (levels c p) = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun i hi => ?_
    have hu := (mem_filter.mp hi).2
    rw [← highest,h.high] at hu
    rcases exhausted _ _ _ D.ij D.ik D.jk i with rfl|rfl|rfl
    · rw [h.i] at hu; omega
    · rw [h.j] at hu; omega
    exact h.k.le
  rw [deficit,Triples.budget,Triples.available,Triples.distance,he,← highest,h.high]
  omega

theorem at_most_one (ha : a ≤ 4) (t : ℕ) : deficit (levels c p) t ≤ 1 := by
  rw [h.cost]; omega

theorem one (ha : a ≤ 4) {t : ℕ} (ht : 0 < deficit (levels c p) t) :
    a - t = 1 := by
  rw [h.cost] at ht; omega

theorem member [NeZero q] : p ∈ q.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨h.prime,(h.prime.dvd_iff_one_le_factorization
    (NeZero.ne q)).mpr (h.total.symm ▸ h.pos),NeZero.ne q⟩

end Edge

end BoxMoments.Conflicts
