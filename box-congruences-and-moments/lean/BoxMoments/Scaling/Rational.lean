module

public import BoxMoments.Cluster.Interpolation

/-!
# Measuring a finite deformation relative to its base parameter

A valuation dominating a component of the special fibre can have
arbitrary rank. Only comparisons to rational powers of one parameter
are used. This avoids a choice of a completion or a uniformizer.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Scaling

structure Mark (L : Type*) [Field L] where
  V : ValuationSubring L
  s : L
  nonzero : s ≠ 0
  small : V.valuation s < 1

namespace Mark

variable {L : Type*} [Field L] [IsAlgClosed L] (M : Mark L)

def root (q : ℚ) : L := (IsAlgClosed.exists_pow_nat_eq (M.s ^ q.num) q.den_pos).choose

def norm (q : ℚ) := M.V.valuation (M.root q)

omit [IsAlgClosed L] in
theorem pos : 0 < M.V.valuation M.s := (M.V.valuation.pos_iff).mpr M.nonzero

theorem power (q : ℚ) : M.norm q ^ q.den = M.V.valuation M.s ^ q.num := by
  have he : M.root q ^ q.den = M.s ^ q.num :=
    (IsAlgClosed.exists_pow_nat_eq _ q.den_pos).choose_spec
  rw [norm,← map_pow,he,map_zpow₀]

theorem norm_zero : M.norm 0 = 1 := by simpa using M.power 0

theorem norm_one : M.norm 1 = M.V.valuation M.s := by simpa using M.power 1

theorem positive (q : ℚ) : 0 < M.norm q := by
  have hp := zpow_pos M.pos q.num
  rw [← M.power] at hp
  apply pos_iff_ne_zero.mpr
  intro hz
  rw [hz,zero_pow q.den_pos.ne'] at hp
  exact lt_irrefl _ hp

theorem decreasing : StrictAnti M.norm := by
  intro x y hxy
  have ht : x.num * (y.den:ℤ) < y.num * (x.den:ℤ) := by
    rw [← x.num_div_den,← y.num_div_den] at hxy
    have hx : 0 < (x.den:ℚ) := Nat.cast_pos.mpr x.den_pos
    have hy : 0 < (y.den:ℚ) := Nat.cast_pos.mpr y.den_pos
    exact_mod_cast (div_lt_div_iff₀ hx hy).mp hxy
  have h := zpow_right_strictAnti₀ M.pos M.small ht
  dsimp only at h
  rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,← M.power,← M.power,← pow_mul,
    ← pow_mul,mul_comm y.den] at h
  exact lt_of_not_ge fun he => h.not_ge (pow_le_pow_left₀ (M.positive x).le he _)

theorem norm_add (x y : ℚ) : M.norm (x+y) = M.norm x * M.norm y := by
  let z := x+y
  have he : z.num * (x.den:ℤ) * y.den =
      x.num * (z.den:ℤ) * y.den + y.num * (z.den:ℤ) * x.den := by
    have hz : (z.num:ℚ) / z.den = (x.num:ℚ) / x.den + (y.num:ℚ) / y.den := by
      rw [z.num_div_den,x.num_div_den,y.num_div_den]
    have hx : (x.den:ℚ) ≠ 0 := (Nat.cast_pos.mpr x.den_pos).ne'
    have hy : (y.den:ℚ) ≠ 0 := (Nat.cast_pos.mpr y.den_pos).ne'
    have hp : (z.den:ℚ) ≠ 0 := (Nat.cast_pos.mpr z.den_pos).ne'
    have hh : (z.num:ℚ) * x.den * y.den =
        (x.num:ℚ) * z.den * y.den + (y.num:ℚ) * z.den * x.den := by
      field_simp at hz
      linarith only [hz]
    exact_mod_cast hh
  have h := congrArg (fun n : ℤ => M.V.valuation M.s ^ n) he
  rw [zpow_add₀ M.pos.ne'] at h
  simp only [zpow_mul,zpow_natCast,← M.power,← pow_mul] at h
  apply (pow_left_inj₀ (M.positive z).le (mul_pos (M.positive x) (M.positive y)).le
    (show z.den * x.den * y.den ≠ 0 from
      (mul_pos (mul_pos z.den_pos x.den_pos) y.den_pos).ne')).mp
  rw [mul_pow]
  rwa [mul_comm x.den z.den,mul_comm y.den z.den,mul_right_comm z.den y.den x.den] at h

end Mark

end BoxMoments.Scaling
