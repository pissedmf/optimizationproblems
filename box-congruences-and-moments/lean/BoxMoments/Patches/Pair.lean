module

public import BoxMoments.Patches.Product

/-!
# Single equations and pairs with disjoint prime supports
-/

@[expose] public section

namespace BoxMoments.Patch

variable {m n d : ℕ} {E : SiteSet} {U V : Form}

theorem Good.single (h : Good m d E U) (hd : 1 ≤ d) : Batch m d E [(U,m)] := by
  refine ⟨?_,hd,?_⟩
  · intro p hp
    exact h.localize (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      (Nat.ordProj_dvd _ _)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨dvd_refl _,h.degree,h.points⟩

theorem Good.pair (h : Good m d E U) (h' : Good n d E V)
    (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (hd : 2 ≤ d) :
    Batch (m*n) d E [(U,m),(V,n)] := by
  refine ⟨?_,hd,?_⟩
  · intro p hp
    have he := Nat.prime_of_mem_primeFactors hp
    have hh := Nat.dvd_of_mem_primeFactors hp
    rcases he.dvd_mul.mp hh with hl | hr
    · apply h.localize he hl
      rw [Nat.factorization_mul hm.ne' hn.ne',add_apply,
        Nat.factorization_eq_zero_of_not_dvd (excludes he hc hl),add_zero]
      exact Nat.ordProj_dvd _ _
    apply h'.localize he hr
    rw [Nat.factorization_mul hm.ne' hn.ne',add_apply,
      Nat.factorization_eq_zero_of_not_dvd (excludes he hc.symm hr),zero_add]
    exact Nat.ordProj_dvd _ _
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨dvd_mul_right _ _,h.degree,h.points⟩
  exact ⟨dvd_mul_left _ _,h'.degree,h'.points⟩

end BoxMoments.Patch
