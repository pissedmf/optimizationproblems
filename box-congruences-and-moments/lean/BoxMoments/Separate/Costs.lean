module

public import BoxMoments.Separate.Factors

/-!
# Tied and untied costs, including a full-depth coefficient

For a coefficient zero modulo p^a choose the lift p^a. This lets
the same norm argument treat the endpoint of the untied range.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Separate

open Pairing Pairing.Local

variable {p a s u v m n f g : ℕ} {A B T : ℤ} {P Q : ℤ[X]}

def cost (a s : ℕ) (x : ℝ) := max s (⌈((a:ℝ)+s)*x⌉₊-s)

theorem cost_le {x : ℝ} :
    cost a s x ≤ f ↔ s ≤ f ∧ ((a:ℝ)+s)*x ≤ s+f := by
  rw [cost,max_le_iff,Nat.sub_le_iff_le_add,Nat.ceil_le,Nat.cast_add,add_comm (f:ℝ)]

theorem share_le (hm : 0 < m) (n : ℕ) : share m n ≤ 1 := by
  rw [share,div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_right (Nat.cast_nonneg n)

theorem share_nonneg (m n : ℕ) : 0 ≤ share m n := by unfold share; positivity

theorem Clears.replace (h : Clears p a A B T P Q) {A' B' : ℤ}
    (ha : (p:ℤ)^a ∣ A'-A) (hb : (p:ℤ)^a ∣ B'-B) : Clears p a A' B' T P Q := by
  intro i
  have he := dvd_add (dvd_add (dvd_mul_of_dvd_left ha ((centred P).coeff i))
    (dvd_mul_of_dvd_left hb ((centred Q).coeff i))) (h i)
  simp only [coeff_add,coeff_C_mul] at he ⊢
  convert he using 1
  ring

def Capped (p a u : ℕ) (A : ℤ) :=
  u ≤ a ∧ ((u < a ∧ Exact p u A) ∨ (u = a ∧ (p:ℤ)^a ∣ A))

theorem Capped.lift (h : Capped p a u A) (hp : p.Prime) :
    ∃ x : ℤ, Exact p u x ∧ (p:ℤ)^a ∣ x-A := by
  rcases h.2 with ⟨_,h⟩|⟨rfl,h⟩
  · exact ⟨A,h,by simp⟩
  refine ⟨(p:ℤ)^u,⟨dvd_refl _,?_⟩,dvd_sub (dvd_refl _) h⟩
  rw [pow_succ]
  have hn : (p:ℤ)^u ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  exact fun h => hp.not_dvd_one (by
    have hh := (Int.mul_dvd_mul_iff_left hn).mp (show (p:ℤ)^u*p ∣ (p:ℤ)^u*1 by simpa using h)
    exact_mod_cast hh)

variable [Fact p.Prime]

theorem Clears.tied (h : Clears p a A B T P Q)
    (ha : Exact p 0 A) (hb : Exact p 0 B) (ht : Capped p a s T)
    (hm : 0 < (centred P).natDegree) (hf : Exact p f (centred P).leadingCoeff) (hs : s ≤ f) :
    cost a s (share (centred P).natDegree (centred Q).natDegree) ≤ f := by
  refine cost_le.mpr ⟨hs,?_⟩
  rcases ht.2 with ⟨_,ht⟩|⟨rfl,_⟩
  · simpa using h.bound ha hb ht (by omega) hm hf
  exact (mul_le_of_le_one_right (by positivity) (share_le hm _)).trans
    (add_le_add le_rfl (Nat.cast_le.mpr hs))

theorem Clears.untied (h : Clears p a A B T P Q)
    (ha : Capped p a u A) (hb : Capped p a v B) (ht : Exact p 0 T)
    (hk : u+v ≤ a) (hm : 0 < (centred P).natDegree) (hf : Exact p f (centred P).leadingCoeff) :
    v + ⌈((a:ℝ)-(u+v))*share (centred P).natDegree (centred Q).natDegree⌉₊ ≤ f := by
  obtain ⟨A',ha,hA⟩ := ha.lift Fact.out
  obtain ⟨B',hb,hB⟩ := hb.lift Fact.out
  have he := (h.replace hA hB).bound ha hb ht (by omega) hm hf
  simp only [Nat.cast_zero,zero_add,add_zero] at he
  have h0 := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk : (u:ℝ)+v ≤ a))
    (share_nonneg (centred P).natDegree (centred Q).natDegree)
  have hv : v ≤ f := by exact_mod_cast (le_add_of_nonneg_right h0).trans he
  rw [add_comm v,← Nat.le_sub_iff_add_le hv,Nat.ceil_le,Nat.cast_sub hv]
  linarith

end BoxMoments.Separate
