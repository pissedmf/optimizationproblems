module

public import BoxMoments.Birational.Divisors

/-!
# Tensor product metric of canonical sections

To read a quotient of nested ideals use metrics on the smaller divisor
and the effective difference. Their product is a metric on the larger
divisor. Division then recovers the chosen difference metric exactly.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Birational.Section

variable {Ω : Type*} (M N : Section Ω)

theorem bound {f g : Ω → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (a : ∃ C, ∀ x, f x ≤ C) (b : ∃ C, ∀ x, g x ≤ C) :
    ∃ C : ℝ, ∀ x, f x * g x ≤ C := by
  obtain ⟨A,hA⟩ := a
  obtain ⟨B,hB⟩ := b
  exact ⟨A*B,fun x => mul_le_mul (hA x) (hB x) (hg x).le ((hf x).le.trans (hA x))⟩

def product : Section Ω where
  norm p x := M.norm p x * N.norm p x
  effective := {
    infinity x := M.effective.infinity x * N.effective.infinity x
    support x := M.effective.support x ∪ N.effective.support x
    one x p hp := by
      rw [Finset.mem_union,not_or] at hp
      rw [M.effective.one x p hp.1,N.effective.one x p hp.2,mul_one]
    bad := M.effective.bad ∪ N.effective.bad
    upper p hp x := by
      rw [Finset.mem_union,not_or] at hp
      exact (mul_le_of_le_one_left (N.effective.positive x |>.2 p).le
        (M.effective.upper p hp.1 x)).trans (N.effective.upper p hp.2 x)
    other p _ := by
      have hb (A : Section Ω) : ∃ C, ∀ z, A.norm p z ≤ C := by
        by_cases hp : p ∈ A.effective.bad
        · exact A.effective.other p hp
        exact ⟨1,A.effective.upper p hp⟩
      exact bound (fun z => (M.effective.positive z).2 p)
        (fun z => (N.effective.positive z).2 p) (hb M) (hb N)
    arch := bound (fun z => (M.effective.positive z).1)
      (fun z => (N.effective.positive z).1) M.effective.arch N.effective.arch
    positive x := ⟨mul_pos (M.effective.positive x).1 (N.effective.positive x).1,
      fun p => mul_pos ((M.effective.positive x).2 p) ((N.effective.positive x).2 p)⟩ }

theorem quotient : (fun p z => (M.product N).norm p z / N.norm p z) = M.norm := by
  funext p z
  exact mul_div_cancel_right₀ _ ((N.effective.positive z).2 p).ne'

theorem product_frame : (M.product N).frame = M.frame + N.frame := by
  funext z
  apply Prod.ext
  · change -Real.log (M.effective.infinity z * N.effective.infinity z) =
      -Real.log (M.effective.infinity z) + -Real.log (N.effective.infinity z)
    rw [Real.log_mul (M.effective.positive z).1.ne' (N.effective.positive z).1.ne',neg_add]
  ext p
  change -Real.log (M.norm p z * N.norm p z) = -Real.log (M.norm p z) + -Real.log (N.norm p z)
  rw [Real.log_mul ((M.effective.positive z).2 p).ne' ((N.effective.positive z).2 p).ne',neg_add]

end BoxMoments.Birational.Section
