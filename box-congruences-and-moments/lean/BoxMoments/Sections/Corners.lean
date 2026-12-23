module

public import BoxMoments.Geometry.Height

/-!
# Finitely many rational perturbations

Rational divisor coefficients may be signed. Use the corners of one
small rational box. For any height vector at least one corner gives
a scalar product no larger than its value at the central real vector.
Every corner can therefore be handled on the same open set.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace BoxMoments.Sections

variable {I : Type*} [Fintype I]

def cast (v : I → ℚ) (i : I) : ℝ := v i

theorem corners {w : I → ℝ} {U : Set (I → ℝ)} (h : U ∈ 𝓝 w) :
    ∃ f : (I → Bool) → I → ℚ, (∀ u, cast (f u) ∈ U) ∧
      ∀ a : I → ℝ, ∃ u, ∀ i, cast (f u) i * a i ≤ w i * a i := by
  obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp h
  choose l hl hl' using fun i => exists_rat_btwn (sub_lt_self (w i) hδ)
  choose r hr hr' using fun i => exists_rat_btwn (lt_add_of_pos_right (w i) hδ)
  let f (u : I → Bool) (i : I) := if u i then l i else r i
  refine ⟨f,fun u => hU ?_,fun a => ⟨fun i => decide (0 ≤ a i),?_⟩⟩
  · rw [Metric.mem_ball,dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq,abs_lt]
    simp only [cast,f]
    split
    · constructor <;> linarith [hl i,hl' i]
    constructor <;> linarith [hr i,hr' i]
  intro i
  by_cases hi : 0 ≤ a i
  · simpa only [cast,f,decide_eq_true hi,ite_true] using
      mul_le_mul_of_nonneg_right (hl' i).le hi
  simpa only [cast,f,decide_eq_false hi,Bool.false_eq_true,ite_false] using
    mul_le_mul_of_nonpos_right (hr i).le (le_of_not_ge hi)

variable {X : Type*} {L : Filter X}

theorem lower_at_real (s : Finset I) (A : X → ℝ) (H : X → I → ℝ)
    {U : Set (I → ℝ)} {w : I → ℝ} (hw : U ∈ 𝓝 w)
    (h : ∀ v : I → ℚ, cast v ∈ U → ∃ C : ℝ, ∀ᶠ x in L,
      A x - C ≤ ∑ i ∈ s, cast v i * H x i) :
    ∃ C : ℝ, ∀ᶠ x in L, A x - C ≤ ∑ i ∈ s, w i * H x i := by
  classical
  obtain ⟨f,hf,hc⟩ := corners hw
  choose C hC using fun u => h (f u) (hf u)
  obtain ⟨u,_,hu⟩ := univ.exists_max_image C univ_nonempty
  refine ⟨C u,?_⟩
  filter_upwards [Filter.eventually_all.mpr hC] with x hx
  obtain ⟨v,hv⟩ := hc (H x)
  exact (sub_le_sub_left (hu v (mem_univ _)) _).trans
    ((hx v).trans (sum_le_sum (fun i _ => hv i)))

end BoxMoments.Sections
