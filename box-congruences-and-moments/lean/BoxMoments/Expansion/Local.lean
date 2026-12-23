module

public import BoxMoments.Expansion.Contact

/-!
# The clustered obstruction from finite polynomial data

Only the original low coefficients and the imposed linear evaluations
are needed. In particular no leading polynomial, multiplicity,
residue jet, or shifted order estimate is an input to this theorem.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Expansion

open Scaling Systems Witness

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
  {L : Type} [Field L] {D : Scale L} {a m K N : ℕ} {ρ : ℝ} {u : ι → ℝ}
  {c : Entries Λ → L[X]} {x p : ι → L[X]}

def Detected (D : Scale L) (K a : ℕ) (c : Entries Λ → L[X]) (x : ι → L[X]) : Prop :=
  ∃ B ∈ tests Λ K, ∃ d Q, Clears B d Q ∧
    let q := withDen (X^a) (Sum.elim c x) Q
    (∀ n, q.coeff n ≠ 0 → D.Exact (q.coeff n) 0) ∧
    ∃ n ≤ a*d+a, q.coeff n ≠ 0

theorem Detected.test (H : Detected D K a c x) (hr : 0 < ρ) (hm : 0 < m)
    {w : PowerSeries L} {z t : L} (ht : D.Exact t (Cluster.step ρ m)) (hz : D.Exact z 0)
    (he : shift z X * w = 1) :
    ∃ B ∈ tests Λ K, ∀ b, Cluster.step ρ m * a < b →
      ¬D.high (Cluster.origin (interpret w z t a ∘ c) (interpret w z t a ∘ x) B) b := by
  obtain ⟨B,hB,d,Q,hq,hp,hh⟩ := H
  have hf : Cluster.origin (interpret w z t a ∘ c) (interpret w z t a ∘ x) =
      atVars (freeze w z t a ∘ Sum.elim c x) := by
    unfold Cluster.origin Cluster.params atVars
    congr 1
    funext j
    cases j <;> rfl
  rw [hf]
  exact ⟨B,hB,survives hq he ht (positive_step hr hm) hz _ hp hh⟩

theorem ceiling [IsAlgClosed L] (P : Cluster.Precision Λ K ρ N) (hk : 0 < K)
    (hr : 0 < ρ) (hm : N*a < m)
    {t : L} (ht : D.Exact t (Cluster.step ρ m))
    (H : Contact D a m u c x p) (H₀ : Detected D K a c x)
    {z : Fin (Cluster.count K m) → D.ring} (hz : Function.Injective (D.red ∘ z))
    (he : ∀ l, D.Exact (z l:L) 0) (hv : ∀ l j, (p j).eval (t*(z l:L)) = 0)
    {i : ι} {n d : ℕ} (hl : D.Exact ((p i).coeff n) (-u i)) (hn : n ≤ a+d) :
    u i ≤ Cluster.eta Λ ρ + Cluster.step ρ m * d := by
  by_contra! hu
  have ha : a < m := lt_of_le_of_lt (Nat.le_mul_of_pos_left a (by have := P.large; omega)) hm
  have hs : 0 ≤ Cluster.eta Λ ρ := by unfold Cluster.eta; positivity
  have hp (j k) : D.high ((p j).coeff k) (-1) := D.lower (H.move j k) (neg_le_neg (H.le j))
  obtain ⟨g,hg,l,w,hw,hw',hj⟩ := gain hr ha hs hk ht hp hl hn hu hz he hv
  have hm' : 0 < m := by omega
  exact (P.gap hk hr hm hg).not_ge
    (Cluster.obstruction P.estimate (H.expansion hr hm' ht (he l).high hw hw') hj
      (H₀.test hr hm' ht (he l) hw'))

end BoxMoments.Expansion
