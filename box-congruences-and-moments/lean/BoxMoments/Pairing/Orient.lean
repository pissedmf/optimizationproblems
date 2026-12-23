module

public import BoxMoments.Pairing.Depth
public import BoxMoments.Arithmetic.Strata
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Choosing the reading before estimating a profile

The only numerical ordering used here is that of the two gcds. It is
equivalent to comparing the two logarithmically weighted depths in (10.3).
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {α β : Type*} {q a b : ℕ} [NeZero q] {s : Finset α} {t : Finset β}
  {z : α → ZMod q} {u : β → ZMod q} {w : α → ℂ} {v : β → ℂ} {K : ℝ}

/-- Restricted estimates are required only for occupied depth pairs
in the selected order, with the minus conditions dropped. -/
def Reading (s : Finset α) (t : Finset β) (z : α → ZMod q) (u : β → ZMod q)
    (w : α → ℂ) (v : β → ℂ) (K : ℝ) :=
  ∀ a b, a ≤ b → (cell z u s t a b).Nonempty →
    Restricted s t (onLevel z u s t a) (target z u) (firstLabel z a b)
      (secondLabel u a b) w v K

theorem oriented (h : Reading s t z u w v K) (ha : a ≤ b) (he : (cell z u s t a b).Nonempty) :
    cross (cell z u s t a b) (pairWeight w v) (pairWeight w v) ≤ K^2 * (mass s w * mass t v) :=
  matched_bound cell_subset cell_matched (h a b ha he)

theorem cell_bound (h : Reading s t z u w v K) (h' : Reading s t z (-u) w v K) (a b : ℕ) :
    cross (cell z u s t a b) (pairWeight w v) (pairWeight w v) ≤ K^2 * (mass s w * mass t v) := by
  classical
  rcases (cell z u s t a b).eq_empty_or_nonempty with he | he
  · rw [he,cross,sum_empty]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
  rcases le_total a b with hle | hle
  · exact oriented h hle he
  have hh : (cell z u s t a b).image dual ⊆ cell z (-u) s t b a := by
    intro e' he'
    obtain ⟨e,hmem,rfl⟩ := mem_image.mp he'
    exact cell_swap hmem
  rw [← dual_cross]
  exact (cross_mono hh _ _).trans (oriented h' hle ((he.image dual).mono hh))

/-- Reassemble the contributions from arbitrary occupied cells. -/
theorem all_cells (h : ∀ a b, (cell z u s t a b).Nonempty →
    cross (cell z u s t a b) (pairWeight w v) (pairWeight w v) ≤
      K^2 * (mass s w * mass t v)) :
    moment s t z u w v ≤ (q.divisors.card : ℝ)^2 * K^2 * (mass s w * mass t v) := by
  let E := equalPairs (s ×ˢ t) (target z u)
  let S := q.divisors ×ˢ q.divisors
  have hi (e : Quad α β) (_ : e ∈ E) : depths z u e ∈ S :=
    mem_product.mpr ⟨depth_mem _,depth_mem _⟩
  rw [moment_eq]
  refine (mass_le_cross _ _ _).trans ?_
  have hs : cross E (pairWeight w v) (pairWeight w v) =
      ∑ c ∈ S, cross (cell z u s t c.1 c.2) (pairWeight w v) (pairWeight w v) :=
    (sum_fiberwise_of_maps_to hi _).symm
  rw [hs]
  refine (sum_le_card_nsmul _ _ (K^2 * (mass s w * mass t v)) (fun c _ => ?_)).trans_eq ?_
  · rcases (cell z u s t c.1 c.2).eq_empty_or_nonempty with he | he
    · rw [he,cross,sum_empty]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    exact h _ _ he
  unfold S
  rw [card_product,nsmul_eq_mul,Nat.cast_mul]
  ring

theorem two_readings (h : Reading s t z u w v K) (h' : Reading s t z (-u) w v K) :
    moment s t z u w v ≤ (q.divisors.card : ℝ)^2 * K^2 * (mass s w * mass t v) :=
  all_cells fun a b _ => cell_bound h h' a b

theorem divisor_subpower {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ C * (N : ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := strata_subpower he
  refine ⟨C,by linarith,fun N hn => ?_⟩
  rw [Nat.card_divisors hn.ne']
  refine h N _ _ hn (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    (fun _ hp => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)) ?_
  exact (Nat.prod_factorization_pow_eq_self hn.ne').le.trans (Nat.le_self_pow (by decide) N)

end BoxMoments.Pairing
