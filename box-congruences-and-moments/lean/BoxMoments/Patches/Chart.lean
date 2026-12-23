module

public import BoxMoments.Patches.Roots
public import BoxMoments.Patches.Supply

/-!
# Rational parametrizations imply integral patches

There is no height restriction on the integer translations of the box.
Only the common denominator and one nonconstant leading numerator need
to be controlled. Heights of the rational parameters are unnecessary.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Patch

/-- Data obtained by clearing the coefficients of a rational parametrization.
The integer parameter values themselves are not prescribed. -/
structure Chart (B : Problem) (D A : ℕ) where
  P : ℤ[X]
  Q : ℤ[X]
  degP : P.natDegree ≤ D
  degQ : Q.natDegree ≤ D
  M : ℕ
  positive : 0 < M
  denom : M ≤ B.N^A
  lead : (0 < P.natDegree ∧ P.leadingCoeff.natAbs ≤ B.N^A) ∨
    (0 < Q.natDegree ∧ Q.leadingCoeff.natAbs ≤ B.N^A)
  nodes : Finset ℚ
  point : ℚ → ℤ × ℤ
  first : ∀ x ∈ nodes, (liftQ P).eval x = (M : ℚ) * (point x).1
  second : ∀ x ∈ nodes, (liftQ Q).eval x = (M : ℚ) * (point x).2
  included : ∀ x ∈ nodes, point x ∈ B.E
  distinct : Set.InjOn point nodes

variable {B : Problem} {D A M : ℕ}

namespace Chart

variable (F : Chart B D A)

theorem scale_exists :
    ∃ a : ℕ, 0 < a ∧ a ≤ B.N^A ∧ ∀ x ∈ F.nodes, ∃ y : ℤ, (a : ℚ)*x = y := by
  rcases F.lead with ⟨hp,hs⟩ | ⟨hq,hs⟩
  · have hn : F.P ≠ 0 := by intro h; simp [h] at hp
    refine ⟨_,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hn),hs,fun x hx => ?_⟩
    exact root_integer (z := (F.M : ℤ)*(F.point x).1) hp (by rw [F.first x hx]; push_cast; rfl)
  · have hn : F.Q ≠ 0 := by intro h; simp [h] at hq
    refine ⟨_,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hn),hs,fun x hx => ?_⟩
    exact root_integer (z := (F.M : ℤ)*(F.point x).2) hq (by rw [F.second x hx]; push_cast; rfl)

def divide (P : ℤ[X]) (M : ℕ) := C ((M : ℚ)⁻¹) * liftQ P

theorem divide_degree (P : ℤ[X]) (M : ℕ) : (divide P M).natDegree ≤ P.natDegree :=
  (natDegree_C_mul_le _ _).trans_eq (lift_degree _)

theorem divide_cleared (P : ℤ[X]) (hM : 0 < M) : Cleared M (divide P M) := by
  refine ⟨P, ?_⟩
  rw [divide, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, one_mul]

theorem divide_value {P : ℤ[X]} {x z : ℤ} (hM : 0 < M) (hv : P.eval x = (M : ℤ)*z) :
    (divide P M).eval (x : ℚ) = (z : ℚ) := by
  rw [divide,eval_mul,eval_C,lift_eval,hv,Int.cast_mul,Int.cast_natCast,
    inv_mul_cancel_left₀ (by positivity)]

theorem model :
    ∃ G : Model B D, G.M ≤ B.N^(A + A*D) ∧ G.nodes.card = F.nodes.card := by
  obtain ⟨a,ha,ha',h⟩ := F.scale_exists
  choose! y hy using h
  let f (z : ℤ) := (z : ℚ) / a
  have hf (x : ℚ) (hx : x ∈ F.nodes) : f (y x) = x := by
    unfold f
    rw [← hy x hx, mul_div_cancel_left₀ _ (by positivity)]
  have hinj : Set.InjOn y F.nodes := fun x hx z hz he =>
    (hf x hx).symm.trans ((congrArg f he).trans (hf z hz))
  let M := F.M * a^D
  have hm : 0 < M := Nat.mul_pos F.positive (Nat.pow_pos ha)
  have hM : M ≤ B.N^(A + A*D) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul F.denom (Nat.pow_le_pow_left ha' _)
  refine ⟨⟨divide (scaled F.P a D) M, divide (scaled F.Q a D) M,
    (divide_degree _ _).trans ((scaled_degree _ _ _).trans F.degP),
    (divide_degree _ _).trans ((scaled_degree _ _ _).trans F.degQ),
    M,hm,divide_cleared _ hm,divide_cleared _ hm,
    F.nodes.image y,F.point ∘ f,?_,?_,?_,?_⟩, hM, card_image_of_injOn hinj⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [Function.comp_apply, hf _ hx]
    exact divide_value hm (scaled_integer_value F.degP (F.first x hx) (hy x hx))
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [Function.comp_apply, hf _ hx]
    exact divide_value hm (scaled_integer_value F.degQ (F.second x hx) (hy x hx))
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [Function.comp_apply,hf _ hx]
    exact F.included x hx
  · intro z hz w hw he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    rw [Function.comp_apply, Function.comp_apply, hf _ hx, hf _ hu] at he
    exact congrArg y (F.distinct hx hu he)

end Chart

/-- Uniform large-modulus formulation of the rational-parameter input,
with rational coefficients presented over a common denominator. -/
def ChartSupply (d : ℕ) : Prop :=
  ∀ γ α : ℝ, 0 < γ → 0 < α → ∃ D A N₀ : ℕ, ∀ B : Problem,
    N₀ ≤ B.N → B.Valid d γ → (B.N : ℝ)^α ≤ B.E.card →
    ∃ F : Chart B D A, (B.N : ℝ)^(α/2) ≤ F.nodes.card

theorem integral_patches {d : ℕ} (h : ChartSupply d) : IntegralSupply d := by
  apply integral_of_model
  intro γ α hγ hα
  obtain ⟨D,A,N₀,he⟩ := h γ α hγ hα
  refine ⟨D,A+A*D,N₀,fun B hn hv hb => ?_⟩
  obtain ⟨F,hf⟩ := he B hn hv hb
  obtain ⟨G,hm,hg⟩ := F.model
  exact ⟨G,hm,by rw [hg]; exact hf⟩

theorem values_of_charts {b c : ℕ} (hbc : b.Coprime c) (h : ChartSupply (max b c)) :
    FewValues b c :=
  rational_values hbc (integral_patches h)

end BoxMoments.Patch
