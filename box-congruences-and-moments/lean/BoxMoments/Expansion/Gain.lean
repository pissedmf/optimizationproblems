module

public import BoxMoments.Expansion.Dilation
public import BoxMoments.Cluster.Precision

/-!
# Finding a large jet at one of the imposed centers

Only finitely many coefficients enter the maximum. The tail past
twice the contact multiplicity has strictly positive order. It
therefore vanishes in the normalized residue polynomial.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Expansion

open Scaling

variable {ι L : Type*} [Fintype ι] [Field L] {D : Scale L} {r b s : ℝ}
  {t : L} {K m a : ℕ} {p : ι → L[X]}

theorem polynomial_peak (hb : 0 ≤ b) (hp : ∀ i n, D.high ((p i).coeff n) (-b))
    (hs : 0 ≤ s) (hl : ∃ i n u, D.Exact ((p i).coeff n) u ∧ u < -s) :
    ∃ g, s < g ∧ (∀ i n, D.high ((p i).coeff n) (-g)) ∧ ∃ i n, D.Exact ((p i).coeff n) (-g) := by
  classical
  let f (j : Σ i, ↥(p i).support) := (p j.1).coeff j.2.val
  obtain ⟨P⟩ := D.peak f hb (fun j => hp j.1 j.2.val)
  have hw (i n) : D.high ((p i).coeff n) (-P.g) := by
    by_cases h : n ∈ (p i).support
    · exact P.get ⟨i,⟨n,h⟩⟩
    rw [notMem_support_iff.mp h]
    exact D.zero _
  obtain ⟨i,n,u,hu,ht⟩ := hl
  have hg : s < P.g := by linarith [hu.bound (hw i n)]
  obtain ⟨j,hj⟩ := P.attains (hs.trans_lt hg)
  exact ⟨P.g,hg,hw,j.1,j.2.val,hj⟩

theorem positive_step {ρ : ℝ} (hr : 0 < ρ) (hm : 0 < m) : 0 < Cluster.step ρ m := by
  unfold Cluster.step Cluster.R
  positivity

theorem step_mul {ρ : ℝ} (hm : 0 < m) : (m:ℝ)*Cluster.step ρ m = 1+ρ/4 := by
  rw [Cluster.step,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  rfl

omit [Fintype ι] in
theorem zoom_tail {ρ : ℝ} (hr : 0 < ρ) (ha : a < m)
    (ht : D.Exact t (Cluster.step ρ m)) (hp : ∀ i n, D.high ((p i).coeff n) (-1))
    {g : ℝ} (hg : 0 < g) (i : ι) (n : ℕ) (hn : 2*m < n) :
    ¬ D.Exact ((zoom t a (p i)).coeff n) (-g) := by
  intro he
  have hm : 0 < m := by omega
  have hw := he.bound (zoom_high ht a (hp i n))
  have hl : (m:ℝ) ≤ (n:ℝ)-a := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show m+a ≤ n by omega)
  linarith [mul_le_mul_of_nonneg_right hl (positive_step hr hm).le,step_mul (ρ := ρ) hm]

/-- The leading regularized order at this mark is at most a plus the
charge d. Only the unregularized charge is spent. -/
theorem gain {ρ u : ℝ} (hr : 0 < ρ) (ha : a < m) (hs : 0 ≤ s) (hk : 0 < K)
    (ht : D.Exact t (Cluster.step ρ m)) (hp : ∀ i n, D.high ((p i).coeff n) (-1))
    {i : ι} {n d : ℕ} (hl : D.Exact ((p i).coeff n) (-u)) (hn : n ≤ a+d)
    (hu : s + Cluster.step ρ m * d < u)
    {z : Fin (Cluster.count K m) → D.ring} (hz : Function.Injective (D.red ∘ z))
    (he : ∀ l, D.Exact (z l:L) 0) (hv : ∀ l j, (p j).eval (t*(z l:L)) = 0) :
    ∃ g, s < g ∧ ∃ l, ∃ w : PowerSeries L, D.series.high w 0 ∧ shift (z l:L) X * w = 1 ∧
      Cluster.Jet D.toGauge K (fun j => interpret w (z l:L) t a (p j)) g := by
  have hm : 0 < m := by omega
  have hr' := positive_step hr hm
  have hb (j k) : D.high ((zoom t a (p j)).coeff k) (-(1+a*Cluster.step ρ m)) := by
    refine D.lower (zoom_high ht a (hp j k)) ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hr'.le]
  have hh : (n:ℝ) - a ≤ d := by
    rw [sub_le_iff_le_add']
    exact_mod_cast hn
  obtain ⟨g,hg,hb',hl'⟩ := polynomial_peak (p := fun j => zoom t a (p j)) (by positivity) hb hs
    ⟨i,n,_,zoom_exact ht a hl,by linarith [mul_le_mul_of_nonneg_right hh hr'.le]⟩
  have hgp := hs.trans_lt hg
  refine ⟨g,hg,jet hk hm hgp a _ hb' (zoom_tail hr ha ht hp hgp) hl' hz he ?_⟩
  intro l j
  rw [zoom_eval,hv,mul_zero]

end BoxMoments.Expansion
