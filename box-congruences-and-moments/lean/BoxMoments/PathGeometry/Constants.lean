module

public import BoxMoments.PathGeometry.Model
public import BoxMoments.Counting.PathEndpoint

/-!
# The cutoff pays for interpolation

The same choice of cutoff works for strict boxes, the endpoint and
general lengths. The shared part of the diagonal cost is independent
of the number of sites.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.PathGeometry

open Geometry Cluster

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
  {K : ℕ} {σ ε : ℝ}

structure Tuned (Λ : Finset (ι → ℕ)) (K : ℕ) (σ : ℝ) : Prop where
  positive : 0 < K
  margin : 0 < σ
  small : (Fintype.card ι : ℝ) * rate K * (3*Path.complexity Λ) ≤ σ/2
  exactSmall : (Fintype.card ι : ℝ)/K ≤ σ/2

theorem complexity (Λ : Finset (ι → ℕ)) : 1 ≤ Path.complexity Λ := Nat.le_add_right _ _

theorem tune [Nonempty ι] (Λ : Finset (ι → ℕ)) (he : 0 < ε) :
    Tuned Λ (Path.cutoff Λ ε) ((ε/2)/(2*(Fintype.card ι : ℝ)^2)) := by
  let n := (Fintype.card ι : ℝ)
  let c := (Path.complexity Λ : ℝ)
  let K := Path.cutoff Λ ε
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 1 ≤ c := Nat.one_le_cast.mpr (complexity Λ)
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have ht : 192*n^3*c/ε ≤ K := Nat.le_ceil _
  have hk : 0 < (K:ℝ) := lt_of_lt_of_le (by positivity) ht
  have hh := (div_le_iff₀ he).mp ht
  have hs : n * rate K * (3*c) ≤ ((ε/2)/(2*n^2))/2 := by
    unfold rate
    field_simp
    linarith [show 0 ≤ n^3*c by positivity]
  refine ⟨Nat.cast_pos.mp hk,by change 0 < (ε/2)/(2*n^2); positivity,hs,?_⟩
  refine le_trans (b := n * rate K * (3*c)) ?_ hs
  change n / K ≤ n * (3 / K) * (3*c)
  field_simp
  linarith

theorem number (h : Tuned Λ K σ) (C : ℝ) :
    ∃ r : ℕ, 3 ≤ r ∧ C + r*(σ/2) ≤ ((r : ℝ)-2)*σ := by
  obtain ⟨r,hr,hh⟩ := copies (half_pos h.margin) (C+σ)
  exact ⟨r,hr,by linarith⟩

variable [DecidableEq ι] [Nonempty ι]

omit [Fintype ι] in
theorem zero_mem (h : Path.Window Λ) : (0 : ι → ℕ) ∈ Λ :=
  h.down_mem (h.axes (Classical.arbitrary ι)) fun _ => Nat.zero_le _

theorem degree_pos (h : Path.Window Λ) : 0 < degree Λ := by
  let i := Classical.arbitrary ι
  apply lt_of_lt_of_le _ (le_sup (f := fun e => ∑ j, e j) (h.axes i))
  apply lt_of_lt_of_le _ (single_le_sum (f := Pi.single i (1 : ℕ))
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp

omit [Nonempty ι] in
theorem volume_log {L : ι → ℕ} (hL : ∀ i, 0 < L i) {x : ι → ℤ}
    (hx : x ∈ sites 0 L) : ∑ j, hInt (x j) ≤ Real.log (boxSize L) := by
  rw [boxSize_cast]
  simpa [volume] using height_budget (fun _ => 1) hL hx univ

end BoxMoments.PathGeometry
