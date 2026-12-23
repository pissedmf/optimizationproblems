module

public import BoxMoments.Cluster.Growth

/-!
# Choosing the loss of contact

The integer N is uniform in all curves, points and numbers of sites.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Cluster

open Witness

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
  {K N m a : ℕ} {ρ g : ℝ}

def step (ρ : ℝ) (m : ℕ) := R ρ / m

structure Precision (Λ : Finset (ι → ℕ)) (K : ℕ) (ρ : ℝ) (N : ℕ) where
  C₀ : ℕ
  estimate : Estimate Λ K C₀
  large : 2 ≤ N
  choice : (C₀ + degree Λ + 1 : ℝ) * R ρ / N < min (ρ/4) (eta Λ ρ / K)

theorem precision (hk : 0 < K) (hr : 0 < ρ) (hd : 0 < degree Λ) :
    ∃ N, Nonempty (Precision Λ K ρ N) := by
  obtain ⟨C₀,hc⟩ := estimate Λ K
  let u := min (ρ/4) (eta Λ ρ / K)
  have hu : 0 < u := by unfold u eta; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 ((C₀ + degree Λ + 1 : ℝ) * R ρ / u))
  obtain ⟨h2,hh⟩ := max_lt_iff.mp hn
  refine ⟨n,⟨C₀,hc,by exact_mod_cast h2.le,?_⟩⟩
  rw [div_lt_iff₀ (show (0:ℝ) < n by linarith),mul_comm (min _ _)]
  exact (div_lt_iff₀ hu).mp hh

theorem Precision.gap (P : Precision Λ K ρ N) (hk : 0 < K) (hr : 0 < ρ)
    (hm : N*a < m) (hg : eta Λ ρ < g) :
    P.C₀ * (step ρ m * a) <
      min (ρ/4) (g/K - ((degree Λ : ℝ)+1)*(step ρ m * a)) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by have := P.large; omega)
  have hr' : 0 < R ρ := by unfold R; positivity
  have hmp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs : step ρ m * a < R ρ / N := by
    rw [step,div_mul_eq_mul_div,div_lt_div_iff₀ hmp hn,mul_assoc,mul_comm (a:ℝ)]
    apply mul_lt_mul_of_pos_left _ hr'
    exact_mod_cast hm
  have hl := (mul_lt_mul_of_pos_left hs (by positivity :
    (0:ℝ) < P.C₀ + degree Λ + 1))
  rw [← mul_div_assoc] at hl
  obtain ⟨ha,hb⟩ := lt_min_iff.mp (hl.trans P.choice)
  have ht := hb.trans (div_lt_div_of_pos_right hg (Nat.cast_pos.mpr hk))
  have hu : 0 ≤ ((degree Λ:ℝ)+1)*(step ρ m * a) := by unfold step; positivity
  apply lt_min <;> linarith

end BoxMoments.Cluster
