import BoxMoments.Patches.Batch

/-!
# Assigning a smooth test to a whole prime power in a product

The common factor `a` need not be coprime to any of the three
individual moduli.
-/

noncomputable section

namespace BoxMoments.Patch

open Polynomial

variable {N a m n k p d : ℕ} {E : SiteSet} {P Q : ℤ[X]} {G : Form}

theorem identity_dvd : identityMod N G P Q ↔ (N : ℤ[X]) ∣ substitute P Q G := by
  rw [identity_iff,← C_dvd_iff_dvd_coeff,C_eq_natCast]

theorem satisfies_of_dvd {z : ℤ × ℤ} (hd : m ∣ n) (h : satisfies n G z) :
    satisfies m G z :=
  satisfies_iff.mpr ((Nat.cast_dvd_cast hd).trans (satisfies_iff.mp h))

theorem excludes (hp : p.Prime) (h : m.Coprime n) (hd : p ∣ m) : ¬p ∣ n := by
  intro hn
  exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd hn)

theorem component (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hmn : m.Coprime n) (hmk : m.Coprime k) (hnk : n.Coprime k)
    (hp : p.Prime) (hd : p ∣ a*(m*n*k)) :
    (p ∣ m ∧ p^(a*(m*n*k)).factorization p ∣ a*m) ∨
    (p ∣ n ∧ p^(a*(m*n*k)).factorization p ∣ a*n) ∨
    (p ∣ k ∧ p^(a*(m*n*k)).factorization p ∣ a*k) ∨
    (p ∣ a ∧ p^(a*(m*n*k)).factorization p ∣ a) := by
  rw [Nat.factorization_mul ha.ne' (by positivity), Nat.factorization_mul (by positivity) hk.ne',
    Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply]
  by_cases h : p ∣ m
  · left
    refine ⟨h,?_⟩
    simpa only [Nat.factorization_eq_zero_of_not_dvd (excludes hp hmn h),
      Nat.factorization_eq_zero_of_not_dvd (excludes hp hmk h),add_zero,
      Nat.factorization_mul ha.ne' hm.ne',Finsupp.add_apply] using Nat.ordProj_dvd (a*m) p
  right
  rw [Nat.factorization_eq_zero_of_not_dvd h,zero_add]
  by_cases h' : p ∣ n
  · left
    refine ⟨h',?_⟩
    simpa only [Nat.factorization_eq_zero_of_not_dvd (excludes hp hnk h'),add_zero,
      Nat.factorization_mul ha.ne' hn.ne',Finsupp.add_apply] using Nat.ordProj_dvd (a*n) p
  right
  rw [Nat.factorization_eq_zero_of_not_dvd h',zero_add]
  by_cases h'' : p ∣ k
  · left
    refine ⟨h'',?_⟩
    simpa only [Nat.factorization_mul ha.ne' hk.ne',Finsupp.add_apply] using Nat.ordProj_dvd (a*k) p
  right
  rw [Nat.factorization_eq_zero_of_not_dvd h'',add_zero]
  exact ⟨(hp.dvd_mul.mp hd).resolve_right (fun h₀ =>
    h'' ((hp.dvd_mul.mp h₀).resolve_left (fun h₁ => h' ((hp.dvd_mul.mp h₁).resolve_left h)))),
    Nat.ordProj_dvd a p⟩

structure Good (m d : ℕ) (E : SiteSet) (G : Form) : Prop where
  degree : G.totalDegree ≤ d
  points : ∀ z ∈ E, satisfies m G z
  regular : ∀ p : ℕ, p.Prime → p ∣ m → ∀ z ∈ E, RegularAt p G z

theorem Good.localize (h : Good m d E G) (hp : p.Prime) (hd : p ∣ m) (hs : N ∣ m) :
    ∃ F : Form, F.totalDegree ≤ d ∧ ∀ z ∈ E, satisfies N F z ∧ RegularAt p F z :=
  ⟨G,h.degree,fun z hz => ⟨satisfies_of_dvd hs (h.points z hz),h.regular p hp hd z hz⟩⟩

theorem triple {U V W : Form} (hd : 3 ≤ d) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hmn : m.Coprime n) (hmk : m.Coprime k) (hnk : n.Coprime k)
    (h : Good m d E U) (h' : Good n d E V) (h'' : Good k d E W) :
    Batch (m*n*k) d E [(U,m),(V,n),(W,k)] := by
  refine ⟨?_,hd,?_⟩
  · intro p hp
    have he := Nat.prime_of_mem_primeFactors hp
    have hh := component (a := 1) (by decide) hm hn hk hmn hmk hnk he
      (by rw [one_mul]; exact Nat.dvd_of_mem_primeFactors hp)
    simp only [one_mul] at hh
    rcases hh with ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,_⟩
    · exact h.localize he hu hv
    · exact h'.localize he hu hv
    · exact h''.localize he hu hv
    exact (he.not_dvd_one hu).elim
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨(dvd_mul_right _ _).trans (dvd_mul_right _ _),h.degree,h.points⟩
  · exact ⟨(dvd_mul_left _ _).trans (dvd_mul_right _ _),h'.degree,h'.points⟩
  exact ⟨dvd_mul_left _ _,h''.degree,h''.points⟩

end BoxMoments.Patch
