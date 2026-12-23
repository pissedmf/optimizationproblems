module

public import BoxMoments.TriangleMoment.Density
public import BoxMoments.Incidence.Applications
public import BoxMoments.TriangleMoment.Fifth

/-!
# The three-edge theorem and the fifth-power proposition

The theorem holds in any ambient modulus with the specified orders.
Only the proposition is restricted to collisions on a strict tile.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.TriangleMoment

open Finset Triples Adelic Cycles Conflicts EdgeWidths Patch

variable {ε γ C : ℝ}

def Sharp (ε C : ℝ) :=
  ∀ (q : ℕ) [NeZero q] (c : Index → ZMod q) (N : Powers) (D : Layout)
    (H : Index → ℕ) (z : Index → ℤ) (s : Index → Finset ℤ),
    N.Orders D (indices c) → Band N → (∀ i, 0 < H i) →
    (∀ i, s i ⊆ units q (z i) (H i)) → ∀ w : Index → ℤ → ℂ,
    mixed s (fun i => reciprocal (c i)) w ≤
      C * volume H ^ ε * density N D H * weightMass s w

theorem sharp (hi : ∀ d, IntegralSupply d) (ht : Pairing.TwoLists)
    (hr : Leading.StrictRanges (fun _ : Index => 1))
    (he : 0 < ε) : ∃ C, 1 ≤ C ∧ Sharp ε C := by
  let γ := min (ε/4) 1
  have hg : 0 < γ := lt_min (by positivity) zero_lt_one
  have hg' : γ ≤ 1 := min_le_right _ _
  have he' : 4*γ ≤ ε := by have : γ ≤ ε/4 := min_le_left _ _; linarith
  obtain ⟨C,hC,hs'⟩ := strict hi ht hr hg hg' hg
  obtain ⟨A,hA,hp⟩ := pairs_at ht he
  obtain ⟨L,_,hb⟩ := energy_bound (show (1:ℝ) ≤ 2 by norm_num) hr he
  let B := max C (constant A L)
  have hB : 1 ≤ B := hC.trans (le_max_left _ _)
  refine ⟨27*B,by linarith,?_⟩
  intro q inst c N D H z s hm hd hh hs w
  let Q := N.Q
  have hf : modulus c univ = Q := hm.full
  have hQ : Q ∣ q := hf ▸ modulus_dvd c univ
  let : NeZero Q := ⟨N.pos.ne'⟩
  let d (i : Index) := Compress.coeff hQ (c i)
  have ho (i : Index) : addOrderOf (c i) ∣ Q := hf ▸ dvd_lcm (mem_univ (α := Index) i)
  have hw : indices d = indices c := funext fun i => Compress.order hQ (ho i)
  have hm' : N.Orders D (indices d) := by rw [hw]; exact hm
  have hs₀ (i : Index) := (hs i).trans (Pairing.units_project hQ _ _)
  rw [Compress.mixed_eq hQ ho (fun i _ h => (mem_units.mp (hs i h)).2) w,
    ← density_eq hm' hh]
  have hscale := zero_le_one.trans (scale_ge_one (sides H) (indices d))
  have hv := Real.rpow_nonneg (volume_nonneg H) ε
  rcases le_total Q (size H univ^2) with hl|hl
  · refine (near hm' rfl hd hh hs₀ w hg hg' he' hC hs' hl).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (by norm_num)) hv) hscale) (weightMass_nonneg _ _)
  have hq' : 1 < Q := N.hp.one_lt.trans_le (Nat.le_of_dvd N.pos
    (Nat.dvd_of_mem_primeFactors (hm'.edge rfl).member))
  refine (far (c := d) hm'.full hq' hh hs₀ w he hA hp hb hl).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (by norm_num)) hv) hscale) (weightMass_nonneg _ _)

variable {pairs : Geometry.FixedPair → Prop}

theorem triangle (hv : ∀ X, pairs X → X.inequality) (hp : PathGeometry.PlaneModels pairs)
    (hi : ∀ d, Incidence.Models pairs d) (two : Incidence.LeadingModels pairs 2)
    (three : Incidence.LeadingModels pairs 3) (he : 0 < ε) :
    ∃ C, 1 ≤ C ∧ Sharp ε C :=
  sharp (fun d => Incidence.patches hv hp (hi d)) (Incidence.two_lists hv hp hi two)
    (Geometry.ranges hv three (fun _ => Nat.one_pos)) he

theorem deeper (hv : ∀ X, pairs X → X.inequality) (hp : PathGeometry.PlaneModels pairs)
    (hi : ∀ d, Incidence.Models pairs d) (two : Incidence.LeadingModels pairs 2)
    (hg : 0 < γ) (he : 0 < ε) : ∃ C, 1 ≤ C ∧ Fifth γ ε C :=
  fifth (fun d => Incidence.patches hv hp (hi d)) (Incidence.two_lists hv hp hi two) hg he

end BoxMoments.TriangleMoment
