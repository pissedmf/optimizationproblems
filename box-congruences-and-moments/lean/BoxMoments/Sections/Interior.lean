module

public import BoxMoments.Sections.Corners

/-!
# Adding an ample class before choosing the rational box
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace BoxMoments.Sections

open Geometry

variable {I : Type*} (N : Numerical I)

theorem add {x y : Fin N.dim → ℝ} (hx : x ∈ N.eff) (hy : y ∈ N.eff) :
    x+y ∈ N.eff := by
  have h := N.convex hx hy (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have he := N.scale 2 (by norm_num) _ h
  rwa [smul_add,smul_smul,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,
    one_smul,one_smul] at he

theorem inside {x A : Fin N.dim → ℝ} (hx : x ∈ N.eff) (hn : A ∈ interior N.eff)
    {η : ℝ} (he : 0 < η) : x + η • A ∈ interior N.eff := by
  let f (z : Fin N.dim → ℝ) := η⁻¹ • (z-x)
  have hf : Continuous f := by unfold f; fun_prop
  have h : f (x+η • A) = A := by simp [f,inv_smul_smul₀ he.ne']
  have hm : interior N.eff ∈ 𝓝 (f (x+η • A)) := by rw [h]; exact isOpen_interior.mem_nhds hn
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (hf.continuousAt hm) ?_
  intro z hz
  have hy := add N hx (N.scale η he.le _ (interior_subset (show f z ∈ interior N.eff from hz)))
  simpa [f,smul_inv_smul₀ he.ne'] using hy

def big (s : Finset I) (A : Fin N.dim → ℝ) (η : ℚ) : Set (I → ℝ) :=
  {w | (∑ i ∈ s, w i • N.cls i) + (η:ℝ) • A ∈ interior N.eff}

theorem big_open (s : Finset I) (A : Fin N.dim → ℝ) (η : ℚ) : IsOpen (big N s A η) := by
  have h : Continuous (fun w : I → ℝ => (∑ i ∈ s, w i • N.cls i) + (η:ℝ) • A) :=
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)).add
      continuous_const
  exact isOpen_interior.preimage h

theorem around {A : Fin N.dim → ℝ} (ha : A ∈ interior N.eff) {η : ℚ} (he : 0 < η)
    {s : Finset I} {w : I → ℝ} (hw : (∑ i ∈ s, w i • N.cls i) ∈ N.eff) :
    big N s A η ∈ 𝓝 w :=
  (big_open N s A η).mem_nhds (inside N hw ha (show 0 < (η:ℝ) by exact_mod_cast he))

end BoxMoments.Sections
