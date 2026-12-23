module

public import BoxMoments.Secants.Moduli

/-!
# Precision in the regular readings

Every odd prime retains its entire exponent on a good reading.
Dropping at most one digit at two works simultaneously on all
nonempty subsets of a pair.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Secants

open Adelic Triples

variable {p r q l g : ℕ}

def keep (q l : ℕ) := q.factorization l - if l = 2 then 1 else 0

theorem recover (hl : 0 < q.factorization l) :
    l^q.factorization l = (if l = 2 then 2 else 1)*l^keep q l := by
  unfold keep
  by_cases h : l = 2
  · rw [ite_eq_left h,ite_eq_left h,← h,← pow_succ',Nat.sub_add_cancel hl]
  rw [ite_eq_right h,ite_eq_right h,one_mul,Nat.sub_zero]

theorem Moduli.retain (U : Moduli p r q) :
    q ≤ 2 * ∏ l ∈ q.primeFactors, l^keep q l := by
  rw [U.factors,prod_pair U.distinct]
  have hp := U.range (l := p) (by simp [U.factors])
  have hr := U.range (l := r) (by simp [U.factors])
  have hh : (if p = 2 then 2 else 1)*(if r = 2 then 2 else 1) ≤ (2:ℕ) := by
    have := U.distinct
    split_ifs <;> omega
  refine (U.split (dvd_refl q)).le.trans ?_
  rw [recover (show 0 < q.factorization p by omega),recover (show 0 < q.factorization r by omega),
    mul_mul_mul_comm]
  exact Nat.mul_le_mul_right _ hh

theorem Moduli.precise (U : Moduli p r q) (hl : l ∈ q.primeFactors)
    (h : ¬ Bad l g) :
    keep q l ≤ available (q.factorization l) (q.factorization l)
      (q.factorization l - g.factorization l) := by
  have hh := U.range hl
  unfold Bad at h
  unfold keep available
  split <;> omega

abbrev Pair := Fin 2
abbrev Inputs := Pair → ℤ

def request (q l : ℕ) (J : Finset Pair) := if J = ∅ then 0 else keep q l

variable {c : Pair → ZMod q}

theorem flat (hc : ∀ i, IsUnit (c i)) (hJ : (J : Finset Pair).Nonempty) (l : ℕ) :
    J.sup (levels c l) = q.factorization l := by
  obtain ⟨i,hi⟩ := hJ
  have he (i) : levels c l i = q.factorization l := by
    rw [levels,exponent,conductor_unit (hc i)]
  exact le_antisymm (Finset.sup_le fun i _ => (he i).le) ((he i).ge.trans (le_sup hi))

theorem compare (U : Moduli p r q) (hc : ∀ i, IsUnit (c i)) (hl : l ∈ q.primeFactors)
    (J : Finset Pair) :
    J.sup (levels c l) ≤ request q l J * 2 ∧ request q l J ≤ J.sup (levels c l) := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp [request]
  rw [flat hc hJ,request,ite_eq_right hJ.ne_empty]
  have hh := U.range hl
  unfold keep
  split <;> omega

theorem capacity {H : Pair → ℕ} (U : Moduli p r q) (hh : ∀ i, 0 < H i)
    (hv : ∏ i, H i ≤ q) (J : Finset Pair) :
    vol (sides H) J ≤ 2 * ((∏ l ∈ q.primeFactors, l^request q l J : ℕ):ℝ) := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · norm_num [request,vol]
  refine (vol_mono (sides_ge_one hh) (subset_univ J)).trans ?_
  change volume H ≤ _
  rw [← volume_cast]
  simp only [request,ite_eq_right hJ.ne_empty]
  exact_mod_cast hv.trans U.retain

variable [NeZero q]

theorem value_exponent (l : ℕ) (z : ZMod q) :
    exponent l z = q.factorization l - (Pairing.depth z).factorization l := by
  rw [exponent,conductor,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply]
  rfl

theorem supported (U : Moduli p r q) (hc : ∀ i, IsUnit (c i)) (hl : l ∈ q.primeFactors)
    (J : Finset Pair) (x : Inputs) (hu : ∀ i, IsUnit (x i : ZMod q))
    (he : Good q (Pairing.depth (part c univ x))) :
    request q l J ≤ Triples.budget J (levels c l) (exponent l (part c J x)) := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp [request]
  have hd : distance J (levels c l) = J.sup (levels c l) := distance_eq fun i _ => by
    rw [flat hc hJ,levels,exponent,conductor_unit (hc i)]
  rw [Triples.budget,hd,flat hc hJ,request,ite_eq_right hJ.ne_empty]
  have ht : (∃ i, J = {i}) ∨ J = univ := by
    clear hd
    revert hJ
    revert J
    decide
  rcases ht with ⟨i,rfl⟩ | rfl
  · rw [part,sum_singleton,exponent,reciprocal_order _ (hu i),conductor_unit (hc i)]
    unfold keep available
    omega
  rw [value_exponent]
  exact U.precise hl (he _ hl)

end BoxMoments.Secants
