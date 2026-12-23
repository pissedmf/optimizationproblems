module

public import BoxMoments.Jets.Survival

/-!
# The universal rescaled Taylor series

Its coefficients are actual polynomials in the weighted table. At
a point of the family it is the rescaled local section. At infinity
it is a polynomial path of degree at most K.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Jets

variable {k σ J ι : Type*} [Field k] {K : ℕ}

abbrev Ring (k σ J ι : Type*) [Field k] (K : ℕ) := MvPolynomial (Option (Slots σ J ι K)) k

def lift : PowerSeries k →+* PowerSeries (Ring k σ J ι K) :=
  (PowerSeries.rescale (X none)).comp (PowerSeries.map C)

def readSeries (z : Option (Slots σ J ι K) → k) := PowerSeries.map (eval z)

theorem read_lift (z : Option (Slots σ J ι K) → k) :
    (readSeries z).comp lift = PowerSeries.rescale (z none) := by
  apply RingHom.ext
  intro f
  ext n
  simp [readSeries,lift,PowerSeries.coeff_map]

def source (A : Rows k σ J ι) (x : σ → k) (p : J) (i : ι) :=
  PowerSeries.mk fun n => A p i n x

variable [Fintype σ]

def entry (A : Rows k σ J ι) (K : ℕ) (p : J) (i : ι) : ℕ → Ring k σ J ι K
  | 0 => 0
  | h+1 => if hh : h < K then X (some (.inr (p,i,⟨h,hh⟩)))
    else X none ^ (h+1-K) * form (A p i (h+1))

def deform (A : Rows k σ J ι) (K : ℕ) (a : σ → k) (p : J) (i : ι) :=
  lift (source A a p i) + PowerSeries.mk (entry A K p i)

theorem actual (A : Rows k σ J ι) (K : ℕ) (a x : σ → k) (p : J) (i : ι)
    (hz : A p i 0 x = 0) (t : k) :
    readSeries (scale weight t (table A K x)) (deform A K a p i) =
      PowerSeries.rescale t (source A (a+x) p i) := by
  rw [deform,map_add,← RingHom.comp_apply,read_lift]
  change PowerSeries.rescale t _ + _ = _
  ext n
  rw [map_add,PowerSeries.coeff_rescale,PowerSeries.coeff_rescale]
  unfold source readSeries
  rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,PowerSeries.coeff_mk,
    map_add,mul_add]
  congr 1
  cases n with
  | zero => rw [entry,map_zero,hz,mul_zero]
  | succ h =>
    rw [entry]
    split
    · rw [eval_X]; rfl
    · rw [map_mul,form_scaled]
      rw [map_pow,eval_X]
      change t^(h+1-K) * (t^K * _) = _
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]

def path (A : Rows k σ J ι) (a : σ → k) (p : J) (y : Slots σ J ι K → k) :
    Path.Slots ι K → k
  | (i,l) => Fin.cases (A p i 0 a) (fun h => y (.inr (p,i,h))) l

theorem at_infinity (A : Rows k σ J ι) (a : σ → k) (p : J) (i : ι)
    (y : Slots σ J ι K → k) :
    readSeries (join 0 y) (deform A K a p i) =
      (Path.paths (path A a p y) i : PowerSeries k) := by
  rw [deform,map_add,← RingHom.comp_apply,read_lift]
  change PowerSeries.rescale 0 _ + _ = _
  ext n
  rw [map_add,PowerSeries.coeff_rescale,Polynomial.coeff_coe]
  unfold source readSeries
  rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  cases n with
  | zero =>
    rw [entry,map_zero,add_zero,pow_zero,one_mul]
    exact (Path.paths_coeff (path A a p y) i 0).symm
  | succ h =>
    rw [zero_pow (Nat.succ_ne_zero _),zero_mul,zero_add,entry]
    split
    next hh =>
      rw [eval_X]
      exact (Path.paths_coeff (path A a p y) i (Fin.succ ⟨h,hh⟩)).symm
    next hh =>
      rw [map_mul,map_pow,eval_X,Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Path.paths_degree _ _).trans_lt (by omega))]
      exact mul_eq_zero_of_left (zero_pow (by omega : h+1-K ≠ 0)) _

end BoxMoments.Jets
