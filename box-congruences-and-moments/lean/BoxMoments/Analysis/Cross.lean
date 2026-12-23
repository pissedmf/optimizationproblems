module

public import BoxMoments.Analysis.Profile
public import BoxMoments.Analysis.Collisions

/-!
# Two profiles at a common target

The permitted event can be a proper subset of the collision set. Taking
the absolute values before discarding conditions permits changing readings.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β γ : Type*} {s : Finset α} {t : Finset β} {E : Finset (α × β)}

/-- Bilinear weight on a pair of finite lists. -/
def pairWeight (w : α → ℂ) (v : β → ℂ) (e : α × β) := w e.1 * v e.2

def cross (E : Finset (α × β)) (w : α → ℂ) (v : β → ℂ) :=
  ∑ e ∈ E, ‖w e.1‖ * ‖v e.2‖

theorem pair_mass (s : Finset α) (t : Finset β) (w : α → ℂ) (v : β → ℂ) :
    mass (s ×ˢ t) (pairWeight w v) = mass s w * mass t v := by
  simp only [mass, sum_product, pairWeight, norm_mul, mul_pow, sum_mul, mul_sum]
  exact sum_comm

theorem pair_norm (s : Finset α) (t : Finset β) (w : α → ℂ) (v : β → ℂ) :
    twoNorm (s ×ˢ t) (pairWeight w v) = twoNorm s w * twoNorm t v := by
  rw [twoNorm,twoNorm,twoNorm,pair_mass,Real.sqrt_mul (mass_nonneg _ _)]

theorem pair_absolute (w : α → ℂ) (v : β → ℂ) :
    absolute (pairWeight w v) = pairWeight (absolute w) (absolute v) := by
  funext x
  simp [absolute,pairWeight]

theorem cross_mono {F : Finset (α × β)} (h : E ⊆ F) (w : α → ℂ) (v : β → ℂ) :
    cross E w v ≤ cross F w v :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem cross_product (s : Finset α) (t : Finset β) (w : α → ℂ) (v : β → ℂ) :
    cross (s ×ˢ t) w v = (∑ x ∈ s, ‖w x‖) * ∑ y ∈ t, ‖v y‖ := by
  simp only [cross,sum_product,sum_mul,mul_sum]
  exact sum_comm

variable [Fintype γ] [DecidableEq γ]

theorem cross_bound (z : α → γ) (u : β → γ) (w : α → ℂ) (v : β → ℂ)
    (hs : ∀ e ∈ E, e.1 ∈ s) (ht : ∀ e ∈ E, e.2 ∈ t) (he : ∀ e ∈ E, z e.1 = u e.2) :
    cross E w v ≤ twoNorm univ (profile s z (absolute w)) *
      twoNorm univ (profile t u (absolute v)) := by
  let f (e : α × β) := z e.1
  have sub (a : γ) : fibre E f a ⊆ fibre s z a ×ˢ fibre t u a := by
    intro e h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hs _ h1,h2⟩,
      mem_filter.mpr ⟨ht _ h1,(he _ h1).symm.trans h2⟩⟩
  calc
    _ = ∑ a, cross (fibre E f a) w v := (sum_fiberwise E f _).symm
    _ ≤ ∑ a, ‖profile s z (absolute w) a‖ * ‖profile t u (absolute v) a‖ := by
      refine sum_le_sum fun a _ => (cross_mono (sub a) _ _).trans_eq ?_
      rw [cross_product, norm_profile_absolute, norm_profile_absolute]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

omit [Fintype γ] in
def equalPairs (s : Finset α) (z : α → γ) : Finset (α × α) :=
  (s ×ˢ s).filter (fun e => z e.1 = z e.2)

omit [Fintype γ] in
@[simp] theorem mem_equalPairs {z : α → γ} {e : α × α} :
    e ∈ equalPairs s z ↔ (e.1 ∈ s ∧ e.2 ∈ s) ∧ z e.1 = z e.2 := by
  rw [equalPairs,mem_filter,mem_product]

omit [Fintype γ] in
theorem cross_eq_collisions (s : Finset α) (z : α → γ) (w : α → ℂ) :
    cross (equalPairs s z) w w = collisions s z w := by
  rw [cross,equalPairs,sum_filter,sum_product,collisions]
  refine sum_congr rfl fun x _ => ?_
  rw [fibre,sum_filter]
  exact sum_congr rfl fun y _ => by simp only [eq_comm]

theorem mass_le_cross (s : Finset α) (z : α → γ) (w : α → ℂ) :
    mass univ (profile s z w) ≤ cross (equalPairs s z) w w := by
  rw [cross_eq_collisions,← absolute_identity]
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (profile_le_absolute _ _ _ _) _

end BoxMoments
