module

public import BoxMoments.PathGeometry.Constants

/-!
# The first height on each path list
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.PathGeometry

open Geometry Cluster Systems

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
  {K r M p : ℕ} {σ A B C₀ θ ρ : ℝ} {pairs : Datum → Prop}
  {x : Fin r → ι → ℤ} {c : Entries Λ → ℤ}

theorem eval_size (j : Λ) {y : ι → ℤ} (hm : 0 < M) (hl : Fintype.card Λ ≤ M)
    (hy : ∀ i, (y i).natAbs ≤ M) (hc : ∀ k, (c k).natAbs ≤ M^(Path.complexity Λ+1)) :
    (evaluate Λ c j y).natAbs ≤ M^(3*Path.complexity Λ) := by
  have he : evaluate Λ c j y = monomials Λ y ⬝ᵥ (fun e => c (j,e)) := by
    simp [evaluate,linear,dotProduct,mul_comm]
  rw [he]
  apply (Modulus.dot_bound (monomials_bound Λ hm hy) (fun e => hc (j,e))).trans
  have hd : degree Λ ≤ Λ.card * degree Λ := Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨_,j.property⟩)
  have ht : degree Λ + 1 ≤ Path.complexity Λ := by
    change degree Λ + 1 ≤ 1 + Λ.card * degree Λ
    omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)).trans ?_
  change M * M^degree Λ * M^(Path.complexity Λ+1) ≤ _
  rw [← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right hm (by omega)

def fixedCost (Λ : Finset (ι → ℕ)) (C₀ : ℝ) :=
  2 * (C₀ + Fintype.card (Entries Λ) * ((Path.complexity Λ+1 : ℕ) : ℝ)) +
    3*(Path.complexity Λ : ℝ)

theorem Congruence.first {H : Heights pairs (Option (Labels Λ r))} {y : H.Y.Point}
    (D : Congruence K ρ H y M p x c C₀ A B) (t : Tuned Λ K σ) (hr : 3 ≤ r)
    (hm : 0 < M) (hp : (M : ℝ)^σ < p) (hl : Fintype.card Λ ≤ M)
    (hs : HasSize M (Path.complexity Λ+1) x c) (j : Λ)
    (hgap : fixedCost Λ C₀ + θ + r*(σ/2) ≤ ((r : ℝ)-2)*σ) :
    H.height y none ≤ H.Y.canonical y - θ * Real.log M +
      ((r:ℝ)+2+correction ι K r)*B := by
  let i : Fin r := ⟨0,by omega⟩
  have hn := Real.log_nonneg (Nat.one_le_cast.mpr hm)
  have he := hInt_bound hm (eval_size j hm hl (hs.1 i) hs.2)
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  have hf : 0 ≤ correction ι K r := by unfold correction rate; positivity
  have hh := mul_le_mul_of_nonneg_left ((D.evaluation i j).trans (add_le_add_left he B)) hf
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.small
    (Nat.cast_nonneg r)) hn
  have hu := mul_le_mul_of_nonneg_right hgap hn
  unfold fixedCost at hu
  have hd := D.diag.bound hr hm hp hs.2
  have hmain := D.main
  unfold correction at *
  linarith only [ht,hu,hh,hd,hmain]

variable [DecidableEq ι]

theorem Equality.first {H : Heights pairs (Option Empty)} {y : H.Y.Point} {L : ι → ℕ}
    (D : Equality K H y (boxSize L) p x C₀ A B) (t : Tuned Λ K σ) (hr : 3 ≤ r)
    (hL : ∀ i, 0 < L i) (hp : (boxSize L : ℝ)^σ < p) (hx : ∀ j, x j ∈ sites 0 L)
    (hgap : 2*C₀ + θ + r*(σ/2) ≤ ((r : ℝ)-2)*σ) :
    H.height y none ≤ H.Y.canonical y - θ * Real.log (boxSize L) + ((r:ℝ)+2)*B := by
  have hm := boxSize_pos hL
  have hn := Real.log_nonneg (Nat.one_le_cast.mpr hm)
  have hd := D.diag.bound (c := fun _ : Empty => 0) (b := 1) hr hm hp (fun i => i.elim)
  simp only [Fintype.card_empty,Nat.cast_zero,zero_mul,add_zero] at hd
  have hu := mul_le_mul_of_nonneg_right hgap hn
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.exactSmall
    (Nat.cast_nonneg r)) hn
  have hv := sum_le_sum (s := univ) fun j _ => volume_log hL (hx j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  have hh := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (Fintype.card ι : ℝ)/K)
  linarith only [ht,hu,hh,hd,D.main]

end BoxMoments.PathGeometry
