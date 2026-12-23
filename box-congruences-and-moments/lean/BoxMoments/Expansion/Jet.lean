module

public import BoxMoments.Expansion.Reduction

/-!
# Passing from a numerator to the actual jet

The denominator is a power of the translated variable, an integral
unit. An extremal coefficient of the numerator forces an extremal
coefficient of the quotient at the same or an earlier index.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace BoxMoments.Expansion

open Scaling

variable {ι L : Type*} [Field L] {D : Scale L} {b g : ℝ}

theorem attained_sum {J : Type*} {I : Finset J} {a : J → L}
    (h : ∀ j ∈ I, D.high (a j) b) (he : D.Exact (∑ j ∈ I, a j) b) :
    ∃ j ∈ I, D.Exact (a j) b := by
  classical
  by_contra! hn
  have ht (i : J) (hi : i ∈ I) : ∃ t, D.high (a i) t ∧ b < t := by
    by_contra! hh
    exact hn i hi (Scale.exact_of_bound (h i hi) hh)
  have H : ∃ t, D.high (∑ j ∈ I, a j) t ∧ b < t := by
    clear he h hn
    induction I using Finset.induction_on with
    | empty => exact ⟨b+1,by rw [sum_empty]; exact D.zero _,by linarith⟩
    | @insert i I hi ih =>
      obtain ⟨s,hs,hs'⟩ := ht i (mem_insert_self _ _)
      obtain ⟨t,hu,hu'⟩ := ih fun j hj => ht j (mem_insert_of_mem hj)
      rw [sum_insert hi]
      exact ⟨min s t,D.add (D.lower hs (min_le_left _ _)) (D.lower hu (min_le_right _ _)),
        lt_min hs' hu'⟩
  obtain ⟨t,ht',hl⟩ := H
  exact hl.not_ge (he.bound ht')

theorem attained_factor {v w : PowerSeries L} {n : ℕ}
    (hv : D.series.high v 0) (hw : D.series.high w b)
    (he : D.Exact (coeff n (v*w)) b) : ∃ j ≤ n, D.Exact (coeff j w) b := by
  rw [coeff_mul] at he
  obtain ⟨⟨i,j⟩,hij,hh⟩ := attained_sum (fun a _ => D.lower
    (D.mul (hv a.1) (hw a.2)) (by simp)) he
  have hm : i+j = n := mem_antidiagonal.mp hij
  refine ⟨j,by omega,Scale.exact_of_bound (hw j) fun t ht => ?_⟩
  simpa using hh.bound (D.mul (hv i) ht)

open Polynomial in
def thaw (w : PowerSeries L) (c : L) (a : ℕ) (p : L[X]) :=
  w ^ a * shift c p

open Polynomial in
theorem thaw_high {c : L} {w : PowerSeries L} (a : ℕ) {p : L[X]}
    (hw : D.series.high w 0) (hc : D.high c 0) (hp : ∀ n, D.high (p.coeff n) b) :
    D.series.high (thaw w c a p) b :=
  D.series.lower (D.series.mul (D.series.pow a hw) (shift_high hc hp)) (by simp)

open Polynomial in
theorem jet {K m : ℕ} (hk : 0 < K) (hm : 0 < m) (hg : 0 < g)
    (a : ℕ) (p : ι → L[X])
    (hb : ∀ i n, D.high ((p i).coeff n) (-g))
    (hd : ∀ i n, 2*m < n → ¬ D.Exact ((p i).coeff n) (-g))
    (ha : ∃ i n, D.Exact ((p i).coeff n) (-g))
    {z : Fin (Cluster.count K m) → D.ring} (hz : Function.Injective (D.red ∘ z))
    (hu : ∀ l, D.Exact (z l : L) 0) (hr : ∀ l i, (p i).eval (z l : L) = 0) :
    ∃ l, ∃ w : PowerSeries L, D.series.high w 0 ∧ shift (z l : L) Polynomial.X * w = 1 ∧
      Cluster.Jet D.toGauge K (fun i => thaw w (z l:L) a (p i)) g := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨l,n,hn,ht⟩ := choose_center hk hm (hb i) (hd i) hi hz (fun l => hr l i)
  obtain ⟨w,hw,he⟩ := translate_inv (hu l)
  have hc := (hu l).high
  have hs (j : ι) := thaw_high a hw hc (hb j)
  have h₀ (j : ι) : coeff 0 (thaw w (z l:L) a (p j)) = 0 := by
    rw [coeff_zero_eq_constantCoeff,thaw,map_mul,constant_shift,hr,mul_zero]
  refine ⟨l,w,hw,he,hg,h₀,hs,?_⟩
  have hh : D.series.high (shift (z l:L) Polynomial.X ^ a) 0 :=
    D.series.lower (D.series.pow a (translate_high hc)) (by simp)
  have he' : D.Exact (coeff n (shift (z l:L) Polynomial.X ^ a * thaw w (z l:L) a (p i)))
      (-g) := by
    rw [thaw,← mul_assoc,← mul_pow,he,one_pow,one_mul]
    exact ht
  obtain ⟨j,hj,hh'⟩ := attained_factor hh (hs i) he'
  cases j with
  | zero => exact (hh'.nz (h₀ i)).elim
  | succ j =>
    have hh₁ := hh'.reciprocal
    rw [neg_neg] at hh₁
    exact ⟨(i,⟨j,by omega⟩),_,hh₁,inv_mul_cancel₀ hh'.nz⟩

end BoxMoments.Expansion
