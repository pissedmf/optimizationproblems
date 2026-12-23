module

public import BoxMoments.Moments.Four
public import BoxMoments.Moments.Three
public import BoxMoments.Analysis.Groups
public import BoxMoments.Moments.Repeated

/-!
# Unit coefficients and subset moments

The order of every coefficient is the modulus. The natural scale is
therefore the maximum of one and the ratio of volume to modulus.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

structure Input (q : ℕ) extends Pairing.Input q where
  unit : IsUnit c

variable {q r : ℕ} {ι : Type*}

namespace Input

variable (i : Input q)

def length : ℝ := i.H
def square := mass i.s i.w
def phase := reciprocal i.c
def value [NeZero q] (u : ZMod q) := ‖wave i.s i.phase i.w u‖^2

theorem length_one : 1 ≤ i.length := Nat.one_le_cast.mpr i.pos
theorem square_nonneg : 0 ≤ i.square := mass_nonneg _ _
theorem value_nonneg [NeZero q] (u : ZMod q) : 0 ≤ i.value u := sq_nonneg _

theorem units (x : ℤ) (hx : x ∈ i.s) : IsUnit (x : ZMod q) := (mem_units.mp (i.sub hx)).2

def reduce (hr : r ∣ q) : Input r where
  c := ZMod.castHom hr _ i.c
  unit := i.unit.map _
  H := i.H
  pos := i.pos
  s := i.s
  sub := i.sub.trans (Pairing.units_project hr _ _)
  a := i.a
  w := absolute i.w

def positive := i.reduce (dvd_refl q)

theorem reduce_phase (hr : r ∣ q) (x : ℤ) (hx : x ∈ i.s) :
    (i.reduce hr).phase x = ZMod.castHom hr _ (i.phase x) :=
  (reduce_reciprocal hr i.c (i.units x hx)).symm

theorem positive_phase : i.positive.phase = i.phase := by
  simp only [positive,phase,reduce,ZMod.castHom_self,RingHom.id_apply]

@[simp] theorem reduce_length (hr : r ∣ q) : (i.reduce hr).length = i.length := rfl
@[simp] theorem reduce_square (hr : r ∣ q) : (i.reduce hr).square = i.square :=
  mass_absolute i.s i.w

end Input

def density (q : ℕ) (U : ℝ) := max 1 (U / q)

def widths (f : ι → Input q) (J : Finset ι) := ∏ i ∈ J, (f i).length
def squares (f : ι → Input q) (J : Finset ι) := ∏ i ∈ J, (f i).square
def moment [NeZero q] (f : ι → Input q) (J : Finset ι) :=
  (∑ u : ZMod q, ∏ i ∈ J, (f i).value u) / (q : ℝ)

theorem width_one (f : ι → Input q) (J : Finset ι) : 1 ≤ widths f J :=
  one_le_prod₀ fun i _ => (f i).length_one

theorem square_nonneg (f : ι → Input q) (J : Finset ι) : 0 ≤ squares f J :=
  prod_nonneg fun i _ => (f i).square_nonneg

theorem density_one (q : ℕ) (U : ℝ) : 1 ≤ density q U := le_max_left _ _

theorem density_nonneg (q : ℕ) (U : ℝ) : 0 ≤ density q U := zero_le_one.trans (density_one _ _)

theorem reduced_widths (f : ι → Input q) (J : Finset ι) (hr : r ∣ q) :
    widths (fun i => (f i).reduce hr) J = widths f J := rfl

theorem reduced_squares (f : ι → Input q) (J : Finset ι) (hr : r ∣ q) :
    squares (fun i => (f i).reduce hr) J = squares f J :=
  prod_congr rfl fun _ _ => Input.reduce_square _ _

variable [NeZero q]

theorem moment_nonneg (f : ι → Input q) (J : Finset ι) : 0 ≤ moment f J :=
  div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun i _ => Input.value_nonneg (f i) _)
    (Nat.cast_nonneg _)

theorem moment_eq (f : ι → Input q) (J : Finset ι) :
    moment f J = mixed (restrict J (fun i => (f i).s)) (restrict J (fun i => (f i).phase))
      (restrict J (fun i => (f i).w)) := by
  rw [moment,mixed_eq]
  refine congrArg (· / (q:ℝ)) (sum_congr rfl fun u _ => ?_)
  exact prod_subtype J (fun _ => Iff.rfl) (fun i => (f i).value u)

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem moment_all (f : ι → Input q) :
    moment f univ = mixed (fun i => (f i).s) (fun i => (f i).phase) (fun i => (f i).w) := by
  rw [mixed_eq]
  rfl

theorem reduced_moment [NeZero r] (f : ι → Input q) (hr : r ∣ q) :
    moment f univ ≤ moment (fun i => (f i).reduce hr) univ := by
  rw [moment_all,moment_all]
  exact reduce_mixed hr _ (fun i => (f i).c) (fun i => (f i).w) (fun i => (f i).units)

end BoxMoments.Widths
