module

public import BoxMoments.Polynomial.Paths

/-!
# Binomial translation inside a down-set

The same coefficient transformation works for evaluation in any
commutative algebra and for extracting partial leading coefficients.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Grid

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

def binomial (a : R) (m k : ℕ) := a^(m-k) * (m.choose k : R)

def shift (Λ : Finset (ι → ℕ)) (c : Coeff ι R) (a : ι → R) : Coeff ι R :=
  fun f => ∑ e ∈ Λ, c e * ∏ i, binomial (a i) (e i) (f i)

theorem binomial_eval (x a : S) (m : ℕ) :
    (∑ k ∈ range (m+1), binomial a m k * x^k) = (x+a)^m := by
  rw [add_pow]
  exact sum_congr rfl fun _ _ => by unfold binomial; ring

theorem shift_sum {Λ : Finset (ι → ℕ)} (h : Path.Window Λ) (c : Coeff ι R)
    (a : ι → R) (φ : R →+* S) (g : ι → ℕ → S) :
    (∑ f ∈ Λ, φ (shift Λ c a f) * ∏ i, g i (f i)) =
      ∑ e ∈ Λ, φ (c e) * ∏ i, ∑ k ∈ range (e i+1), binomial (φ (a i)) (e i) k * g i k := by
  simp only [shift,map_sum,map_mul,map_prod,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hs : rect e ⊆ Λ := fun f hf => h.down e he f (mem_rect.mp hf)
  rw [← sum_subset hs,prod_univ_sum,mul_sum]
  · refine sum_congr rfl fun f _ => ?_
    simp only [mul_assoc,prod_mul_distrib,binomial,map_mul,map_pow,map_natCast]
  · intro f _ hf
    rw [mem_rect] at hf
    push Not at hf
    obtain ⟨i,hi⟩ := hf
    rw [prod_eq_zero (mem_univ i)
      (by simp [binomial,Nat.choose_eq_zero_of_lt hi]),mul_zero,zero_mul]

theorem value_shift {Λ : Finset (ι → ℕ)} (h : Path.Window Λ) (c : Coeff ι R)
    (a : ι → R) (φ : R →+* S) (x : ι → S) :
    value Λ (shift Λ c a) φ x = value Λ c φ (fun i => x i + φ (a i)) := by
  rw [value,value,shift_sum h c a φ (fun i k => x i^k)]
  simp only [binomial_eval]

omit [Fintype ι] in
theorem factor_shift {d : ι → ℕ} (J : Finset ι) (x a : ι → R) (i : ι)
    {m : ℕ} (hm : m ≤ d i) :
    (∑ k ∈ range (m+1), binomial (a i) m k * factor d J x i k) =
      factor d J (x+a) i m := by
  by_cases hj : i ∈ J
  · simp only [factor,ite_eq_left hj]
    rcases hm.eq_or_lt with he|hl
    · subst m
      rw [sum_eq_single_of_mem (d i) (mem_range.mpr (Nat.lt_succ_self _))]
      · simp [binomial]
      · intro k _ hk
        simp [hk]
    · rw [ite_eq_right hl.ne]
      exact sum_eq_zero fun k hk => by
        have hs : k < d i := (Nat.le_of_lt_succ (mem_range.mp hk)).trans_lt hl
        simp [hs.ne]
  simp only [factor,ite_eq_right hj,Pi.add_apply,binomial_eval]

theorem top_shift {d : ι → ℕ} (hd : ∀ i, 0 < d i) (c : Coeff ι R)
    (a : ι → R) (J : Finset ι) (x : ι → R) :
    top d (shift (rect d) c a) J x = top d c J (x+a) := by
  have he := shift_sum (Path.rect_window hd) c a (RingHom.id R) (factor d J x)
  simp only [RingHom.id_apply] at he
  rw [top,he,top]
  refine sum_congr rfl fun e hm => congrArg (c e * ·) ?_
  exact prod_congr rfl fun i _ => factor_shift J x a i (mem_rect.mp hm i)

end BoxMoments.Grid
