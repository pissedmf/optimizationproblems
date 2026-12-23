module

public import BoxMoments.Cluster.Truncate

/-!
# Freezing parameters and truncating the displacement

The zeroth coefficient of a path is fixed at its base point. The first
K positive coefficients are those of the rescaled displacement.
-/

@[expose] public section

noncomputable section

open PowerSeries

namespace BoxMoments.Cluster

open Witness

variable {ι L : Type*} [Field L] {D : Gauge L} {K : ℕ} {g b δ : ℝ} {t : L}

theorem rescaled {f : PowerSeries L} (hf : D.series.high f b)
    (ht : D.high t δ) (hd : 0 ≤ δ) :
    D.series.Close δ b (rescale t f) (C (constantCoeff f)) := by
  have h (n) : D.high (coeff n (rescale t f)) (n*δ+b) := by
    rw [coeff_rescale]
    exact D.mul (D.pow n ht) (hf n)
  refine ⟨fun n => D.lower (h n) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]),?_,?_⟩
  · exact D.constant (by simpa only [coeff_zero_eq_constantCoeff] using hf 0)
  intro n
  rw [map_sub,coeff_C]
  rcases n with _|n
  · rw [ite_eq_left rfl,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff,sub_self]
    exact D.zero _
  rw [ite_eq_right (Nat.succ_ne_zero _),sub_zero]
  exact D.lower (h _) (by rw [Nat.cast_succ,add_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) n])

def frozen (K : ℕ) (x : ι → PowerSeries L) (u : ι → PowerSeries L) (t : L)
    (s : Path.Slots ι K) : L :=
  coeff s.2.val (C (constantCoeff (x s.1)) + rescale t (u s.1))

variable {x u : ι → PowerSeries L}

theorem Jet.initial (h : Jet D K u g) (x : ι → PowerSeries L) (t : L) (i : ι) :
    frozen K x u t (i,0) = constantCoeff (x i) := by
  unfold frozen
  rw [Fin.val_zero,map_add,coeff_C,ite_eq_left rfl,coeff_rescale,h.vanishes,mul_zero,add_zero]

theorem positive_slot (x u : ι → PowerSeries L) (t : L) (s : Index ι K) :
    frozen K x u t (s.1,s.2.succ) = entry u s * t ^ (s.2.val+1) := by
  unfold frozen entry
  rw [Fin.val_succ,map_add,coeff_C,ite_eq_right (Nat.succ_ne_zero _),zero_add,coeff_rescale,mul_comm]

theorem Jet.freeze (h : Jet D K u g) (hb : 0 ≤ b) (hx : ∀ j, D.series.high (x j) (-b))
    (ht : D.high t (g/K)) (ha : ∀ s : Index ι K, D.high (entry u s * t ^ (s.2.val+1)) 0)
    (i : ι) :
    D.series.Close (g/K) (-b) (rescale t (x i + u i))
      (Path.paths (frozen K x u t) i : PowerSeries L) := by
  have hd := div_nonneg h.positive.le (Nat.cast_nonneg (α := ℝ) K)
  have hf := rescaled (hx i) ht hd
  let w := C (constantCoeff (x i)) + rescale t (u i)
  let y : PowerSeries L := Path.paths (frozen K x u t) i
  have hl (n : ℕ) (hn : K < n) : D.high (coeff n w) (g/K) := by
    unfold w
    rw [map_add,coeff_C,ite_eq_right (by omega),zero_add]
    exact h.tail ht i hn
  have hm : D.series.high w (-b) := by
    intro n
    rcases n with _|n
    · unfold w
      rw [map_add,coeff_rescale,h.vanishes,mul_zero,add_zero]
      exact hf.right 0
    by_cases hn : n < K
    · have hh := ha (i,⟨n,hn⟩)
      rw [← positive_slot x u] at hh
      exact D.lower hh (by linarith)
    exact D.lower (hl _ (by omega)) (by linarith)
  have hw (n : ℕ) (hn : n ≤ K) : coeff n y = coeff n w := by
    rw [show y = (Path.paths (frozen K x u t) i : PowerSeries L) from rfl,Polynomial.coeff_coe]
    exact Path.paths_coeff _ i ⟨n,Nat.lt_succ_of_le hn⟩
  have hz (n : ℕ) (hn : K < n) : coeff n y = 0 := by
    unfold y
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Path.paths_degree _ _).trans_lt hn)
  rw [map_add]
  refine ⟨D.series.add hf.left (fun n => ?_),?_,?_⟩
  · rcases n with _|n
    · rw [coeff_rescale,h.vanishes,mul_zero]; exact D.zero _
    by_cases hn : n < K
    · rw [coeff_rescale,mul_comm]
      exact D.lower (ha (i,⟨n,hn⟩)) (by linarith)
    exact D.lower (h.tail ht i (by omega)) (by linarith)
  · change D.series.high y _
    intro n
    rcases le_or_gt n K with hn|hn
    · rw [hw n hn]; exact hm _
    rw [hz n hn]; exact D.zero _
  change D.series.high (_ - y) _
  rw [show rescale t (x i) + rescale t (u i) - y =
    (rescale t (x i) - C (constantCoeff (x i))) + (w-y) by unfold w; ring]
  apply D.series.add hf.diff
  intro n
  rw [map_sub]
  rcases le_or_gt n K with hn|hn
  · rw [hw n hn,sub_self]; exact D.zero _
  rw [hz n hn,sub_zero]
  exact D.lower (hl n hn) (by linarith)

end BoxMoments.Cluster
