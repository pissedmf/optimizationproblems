module

public import ModularHyperbolas.Counting
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Fourth-power fibres and plane sections

This file proves the finite reduction in Section 12.2. Write the three shifted
coordinates at a base site as `u`. Inside its residue class a new site has
coordinates `u + p • r`. We use integers throughout, clearing the denominator
of the plane to avoid division in the localization at `p`.

* `det_eq_zero` uses a linear congruence and an archimedean minor bound.
* `plane_quadratic` extracts a common plane and a quadratic congruence from
  any two nonparallel displacements.
* `short_side` injects a residue class into a two-dimensional fibre if one
  side has length at most `p`.
* `fibre_cover` gives the line or plane alternative for the remaining boxes.

The counting estimates used before and after this reduction are separate.
-/

@[expose] public section

namespace ModularHyperbolas.FourthPower

/-- Coordinates for sites, displacements and side bounds. -/
structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ

/-- Each of the three shifted coordinates is a unit modulo a prime `p`. -/
def UnitsAt (p : ℤ) (u : Triple) : Prop :=
  ¬ p ∣ u.x ∧ ¬ p ∣ u.y ∧ ¬ p ∣ u.z

/-- A box centered at zero, described by bounds on absolute displacements. -/
def Bounded (h r : Triple) : Prop :=
  |r.x| ≤ h.x ∧ |r.y| ≤ h.y ∧ |r.z| ≤ h.z

/-- A size condition under which minors divisible by `p` must vanish. -/
def Small (p : ℤ) (h : Triple) : Prop :=
  1 ≤ h.x ∧ 1 ≤ h.y ∧ 1 ≤ h.z ∧ 6 * h.x * h.y * h.z < p

/-- The translated product remains in the same fibre modulo `p^4`. -/
def SameFibre (p : ℤ) (u r : Triple) : Prop :=
  u.x * u.y * u.z ≡ (u.x + p * r.x) * (u.y + p * r.y) * (u.z + p * r.z) [ZMOD p ^ 4]

/-- The gradient of the product at `u`, applied to `r`. -/
def linear (u r : Triple) : ℤ :=
  u.y * u.z * r.x + u.x * u.z * r.y + u.x * u.y * r.z

/-- Oriented coefficients of the plane spanned by `a` and `b`. -/
def normal (a b : Triple) : Triple :=
  ⟨a.y * b.z - b.y * a.z, a.z * b.x - b.z * a.x, a.x * b.y - b.x * a.y⟩

/-- The determinant of the matrix with rows `a`, `b` and `r`. -/
def det (a b r : Triple) : ℤ :=
  (normal a b).x * r.x + (normal a b).y * r.y + (normal a b).z * r.z

variable {p : ℤ} {u h a b r : Triple}

theorem unitsAt_of_product (hu : ¬ p ∣ u.x * u.y * u.z) : UnitsAt p u :=
  ⟨fun hx => hu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx _) _),
    fun hy => hu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy _) _),
    fun hz => hu (dvd_mul_of_dvd_right hz _)⟩

/-- Keep the terms of orders one through three after removing one power of `p`. -/
private theorem expanded (hp : Prime p) (hr : SameFibre p u r) :
    p ^ 3 ∣ linear u r + p * (u.z * r.x * r.y + (u.y * r.x + u.x * r.y) * r.z) +
      p ^ 2 * r.x * r.y * r.z := by
  apply (mul_dvd_mul_iff_left hp.ne_zero).mp
  have hd := Int.modEq_iff_dvd.mp hr
  unfold linear
  convert! hd using 1 <;> ring

/-- First-order congruence, written without inverses. -/
theorem linear_dvd (hp : Prime p) (hr : SameFibre p u r) : p ∣ linear u r := by
  obtain ⟨k, hk⟩ := expanded hp hr
  refine ⟨p ^ 2 * k - (u.z * r.x * r.y + (u.y * r.x + u.x * r.y) * r.z) -
    p * r.x * r.y * r.z, ?_⟩
  linear_combination hk

/-- First-order congruences for the two coefficients left after clearing
the third coordinate using the normal vector. -/
private theorem normal_congruences (ha : p ∣ linear u a) (hb : p ∣ linear u b) :
    p ∣ (normal a b).z * (u.y * u.z) - (normal a b).x * (u.x * u.y) ∧
    p ∣ (normal a b).z * (u.x * u.z) - (normal a b).y * (u.x * u.y) := by
  constructor
  · convert! dvd_sub (dvd_mul_of_dvd_right ha b.y) (dvd_mul_of_dvd_right hb a.y) using 1
    simp only [normal, linear]
    ring
  · convert! dvd_sub (dvd_mul_of_dvd_right hb a.x) (dvd_mul_of_dvd_right ha b.x) using 1
    simp only [normal, linear]
    ring

private theorem unit_mul (hp : Prime p) {m n : ℤ} (hm : ¬ p ∣ m) (hn : ¬ p ∣ n) :
    ¬ p ∣ m * n :=
  fun hd => (hp.dvd_or_dvd hd).elim hm hn

/-- The linear congruence makes any three displacement rows dependent modulo `p`. -/
theorem det_dvd (hp : Prime p) (hu : UnitsAt p u)
    (ha : SameFibre p u a) (hb : SameFibre p u b) (hr : SameFibre p u r) :
    p ∣ det a b r := by
  obtain ⟨hx, hy⟩ := normal_congruences (linear_dvd hp ha) (linear_dvd hp hb)
  have hd : p ∣ u.x * u.y * det a b r := by
    convert! dvd_sub (dvd_sub (dvd_mul_of_dvd_right (linear_dvd hp hr) (normal a b).z)
      (dvd_mul_of_dvd_left hx r.x)) (dvd_mul_of_dvd_left hy r.y) using 1
    unfold det linear
    ring
  exact (hp.dvd_or_dvd hd).resolve_left (unit_mul hp hu.1 hu.2.1)

private theorem abs_product {a b m n : ℤ} (ha : |a| ≤ m) (hb : |b| ≤ n) :
    |a * b| ≤ m * n := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem abs_minor {a b c d m n : ℤ}
    (ha : |a| ≤ m) (hb : |b| ≤ n) (hc : |c| ≤ m) (hd : |d| ≤ n) :
    |a * b - c * d| ≤ 2 * m * n := by
  apply (abs_sub _ _).trans
  calc
    _ ≤ m * n + m * n := add_le_add (abs_product ha hb) (abs_product hc hd)
    _ = _ := by ring

/-- Size bound for the three-row determinant. -/
theorem abs_det_le (ha : Bounded h a) (hb : Bounded h b) (hr : Bounded h r) :
    |det a b r| ≤ 6 * h.x * h.y * h.z := by
  have hx := abs_product (abs_minor ha.2.1 hb.2.2 hb.2.1 ha.2.2) hr.1
  have hy := abs_product (abs_minor ha.2.2 hb.1 hb.2.2 ha.1) hr.2.1
  have hz := abs_product (abs_minor ha.1 hb.2.1 hb.1 ha.2.1) hr.2.2
  unfold det normal
  simp only
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz).trans
  exact le_of_eq (by ring)

/-- Every three bounded rows in the given fibre have zero integer determinant. -/
theorem det_eq_zero (hp : Prime p) (hu : UnitsAt p u) (hs : Small p h)
    (ha : Bounded h a) (hb : Bounded h b) (hr : Bounded h r)
    (fa : SameFibre p u a) (fb : SameFibre p u b) (fr : SameFibre p u r) :
    det a b r = 0 :=
  Int.eq_zero_of_abs_lt_dvd (det_dvd hp hu fa fb fr)
    ((abs_det_le ha hb hr).trans_lt hs.2.2.2)


/-- A nonzero normal vector over the integers witnesses two independent rows. -/
def Independent (a b : Triple) : Prop :=
  (normal a b).x ≠ 0 ∨ (normal a b).y ≠ 0 ∨ (normal a b).z ≠ 0

private theorem minor_lt {x y z c : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hs : 6 * x * y * z < p) (hc : |c| ≤ 2 * x * y) : |c| < p := by
  have hm := mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ y by omega)
  have hxyz := mul_le_mul_of_nonneg_left hz hm
  apply hc.trans_lt
  linarith

private theorem normal_lt (hs : Small p h) (ha : Bounded h a) (hb : Bounded h b) :
    |(normal a b).x| < p ∧ |(normal a b).y| < p ∧ |(normal a b).z| < p := by
  obtain ⟨hx, hy, hz, hv⟩ := hs
  exact ⟨minor_lt hy hz hx (by linarith only [hv]) (abs_minor ha.2.1 hb.2.2 hb.2.1 ha.2.2),
    minor_lt hz hx hy (by linarith only [hv]) (abs_minor ha.2.2 hb.1 hb.2.2 ha.1),
    minor_lt hx hy hz hv (abs_minor ha.1 hb.2.1 hb.1 ha.2.1)⟩

private theorem transfer_dvd (hp : Prime p) {d s X Z : ℤ}
    (hc : p ∣ d * X - s * Z) (hx : ¬ p ∣ X) (hz : ¬ p ∣ Z) :
    p ∣ d ↔ p ∣ s := by
  constructor
  · intro hd
    have h := dvd_sub (dvd_mul_of_dvd_left hd X) hc
    rw [sub_sub_cancel] at h
    exact (hp.dvd_or_dvd h).resolve_right hz
  · intro hs
    have h := dvd_add hc (dvd_mul_of_dvd_left hs Z)
    rw [sub_add_cancel] at h
    exact (hp.dvd_or_dvd h).resolve_right hx

/-- Independence over the integers gives a normal with every coordinate a unit
modulo `p`, using the minor bound and the linear congruences. -/
theorem normal_units (hp : Prime p) (hu : UnitsAt p u) (hs : Small p h)
    (ha : Bounded h a) (hb : Bounded h b)
    (fa : SameFibre p u a) (fb : SameFibre p u b) (hi : Independent a b) :
    UnitsAt p (normal a b) := by
  obtain ⟨hx, hy⟩ := normal_congruences (linear_dvd hp fa) (linear_dvd hp fb)
  have hz := unit_mul hp hu.1 hu.2.1
  have tx := transfer_dvd hp hx (unit_mul hp hu.2.1 hu.2.2) hz
  have ty := transfer_dvd hp hy (unit_mul hp hu.1 hu.2.2) hz
  have hn : ¬ p ∣ (normal a b).z := by
    intro hd
    obtain ⟨mx, my, mz⟩ := normal_lt hs ha hb
    rcases hi with hne | hne | hne
    · exact hne (Int.eq_zero_of_abs_lt_dvd (tx.mp hd) mx)
    · exact hne (Int.eq_zero_of_abs_lt_dvd (ty.mp hd) my)
    · exact hne (Int.eq_zero_of_abs_lt_dvd hd mz)
  exact ⟨mt tx.mpr hn, mt ty.mpr hn, hn⟩

/-- A quadratic in the first two displacements. The mixed coefficient is
`n.z * u.z - n.y * u.y - n.x * u.x` and the first square coefficient is
`-u.y * n.x`. Here `n` is the integer normal. -/
def quadratic (u n : Triple) (s t x y : ℤ) : ℤ :=
  s * x + t * y + n.z * u.z * x * y - (u.y * x + u.x * y) * (n.x * x + n.y * y)

/-- Clear denominators before dividing by `p²`. The linear coefficients `s` and `t`
already account for the extra factor `p` in the first-order terms. -/
theorem quadratic_dvd (hp : Prime p) (fr : SameFibre p u r) {n : Triple} {s t : ℤ}
    (hs : n.z * (u.y * u.z) - n.x * (u.x * u.y) = p * s)
    (ht : n.z * (u.x * u.z) - n.y * (u.x * u.y) = p * t)
    (hr : n.x * r.x + n.y * r.y + n.z * r.z = 0) :
    p ∣ quadratic u n s t r.x r.y := by
  obtain ⟨k, hk⟩ := expanded hp fr
  refine ⟨p * n.z * k - n.z * r.x * r.y * r.z, ?_⟩
  apply mul_left_cancel₀ hp.ne_zero
  unfold quadratic
  unfold linear at hk
  linear_combination n.z * hk - r.x * hs - r.y * ht -
    (u.x * u.y + p * (u.y * r.x + u.x * r.y)) * hr

/-- Two nonparallel admissible displacements determine a single integer plane
and a single quadratic congruence containing all bounded displacements in the
fibre. The coefficient of the first square is nonzero modulo `p`. -/
theorem plane_quadratic (hp : Prime p) (hu : UnitsAt p u) (hs : Small p h)
    (ha : Bounded h a) (hb : Bounded h b)
    (fa : SameFibre p u a) (fb : SameFibre p u b) (hi : Independent a b) :
    ∃ n : Triple, ∃ s t : ℤ, n = normal a b ∧ UnitsAt p n ∧ ¬ p ∣ -u.y * n.x ∧
      ∀ r : Triple, Bounded h r → SameFibre p u r →
        n.x * r.x + n.y * r.y + n.z * r.z = 0 ∧ p ∣ quadratic u n s t r.x r.y := by
  obtain ⟨⟨s, hs'⟩, ⟨t, ht'⟩⟩ := normal_congruences (linear_dvd hp fa) (linear_dvd hp fb)
  have hn := normal_units hp hu hs ha hb fa fb hi
  refine ⟨normal a b, s, t, rfl, hn, unit_mul hp (mt dvd_neg.mp hu.2.1) hn.1, ?_⟩
  intro r hr fr
  have hd := det_eq_zero hp hu hs ha hb hr fa fb fr
  exact ⟨hd, quadratic_dvd hp fr hs' ht' hd⟩

open MvPolynomial

/-- The polynomial over the integers whose reduction is used at the projected sites. -/
noncomputable def equation (u n : Triple) (s t : ℤ) : MvPolynomial (Fin 2) ℤ :=
  C s * X 0 + C t * X 1 +
  C (n.z * u.z - n.y * u.y - n.x * u.x) * X 0 * X 1 +
  C (-u.y * n.x) * X 0 * X 0 + C (-u.x * n.y) * X 1 * X 1

/-- Forget the third displacement. -/
def project (r : Triple) (i : Fin 2) : ℤ :=
  if i = 0 then r.x else r.y

theorem eval_equation (u n r : Triple) (s t : ℤ) :
    eval (project r) (equation u n s t) = quadratic u n s t r.x r.y := by
  simp [equation, project, quadratic]
  ring

theorem pderiv_equation (u n : Triple) (s t : ℤ) :
    pderiv 0 (equation u n s t) =
      C s + C (n.z * u.z - n.y * u.y - n.x * u.x) * X 1 +
      C (2 * (-u.y * n.x)) * X 0 := by
  simp [equation, pderiv_X]
  ring

theorem pderiv_twice (u n : Triple) (s t : ℤ) :
    pderiv 0 (pderiv 0 (equation u n s t)) = C (2 * (-u.y * n.x)) := by
  rw [pderiv_equation]
  simp only [map_add, pderiv_C, pderiv_mul, pderiv_X, Pi.single_apply]
  simp

private theorem linear_degree (c : ℤ) (i : Fin 2) :
    (C c * X i).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private theorem monomial_degree (c : ℤ) (i j : Fin 2) :
    (C c * X i * X j).totalDegree ≤ 2 := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  exact Nat.add_le_add_right (linear_degree c i) 1

theorem equation_degree (u n : Triple) (s t : ℤ) :
    (equation u n s t).totalDegree ≤ 2 := by
  unfold equation
  have hl (c : ℤ) (i : Fin 2) : (C c * X i).totalDegree ≤ 2 :=
    (linear_degree c i).trans (by decide)
  refine (totalDegree_add _ _).trans (max_le ?_ (monomial_degree _ _ _))
  refine (totalDegree_add _ _).trans (max_le ?_ (monomial_degree _ _ _))
  refine (totalDegree_add _ _).trans (max_le ?_ (monomial_degree _ _ _))
  exact (totalDegree_add _ _).trans (max_le (hl _ _) (hl _ _))

theorem pderiv_equation_degree (u n : Triple) (s t : ℤ) :
    (pderiv 0 (equation u n s t)).totalDegree ≤ 1 := by
  rw [pderiv_equation]
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; decide) (linear_degree _ _)))
    (linear_degree _ _))

/-- A zero of a polynomial modulo `p` where its first partial is a unit. -/
def RegularAt (p : ℤ) (F : MvPolynomial (Fin 2) ℤ) (r : Triple) : Prop :=
  p ∣ eval (project r) F ∧ ¬ p ∣ eval (project r) (pderiv 0 F)

/-- At every projected site the quadratic or its first partial has a regular
zero. This only needs that the prime is odd and the square coefficient a unit. -/
theorem regular_split (hp : Prime p) (hodd : 2 < p) {n : Triple} {s t : ℤ}
    (hc : ¬ p ∣ -u.y * n.x) (hr : p ∣ quadratic u n s t r.x r.y) :
    RegularAt p (equation u n s t) r ∨ RegularAt p (pderiv 0 (equation u n s t)) r := by
  by_cases hd : p ∣ eval (project r) (pderiv 0 (equation u n s t))
  · right
    refine ⟨hd, ?_⟩
    rw [pderiv_twice, eval_C]
    exact unit_mul hp (fun hdv => (not_le.mpr hodd) (Int.le_of_dvd (by decide) hdv)) hc
  · left
    exact ⟨by rwa [eval_equation], hd⟩

/-- Common plane and two bounded-degree equations covering the projection.
The same polynomial `F` works for every displacement. Each site is a zero of
`F`, and at least one of `F` and its first partial has a regular zero there. -/
theorem smooth_cover (hp : Prime p) (hodd : 2 < p) (hu : UnitsAt p u) (hs : Small p h)
    (ha : Bounded h a) (hb : Bounded h b)
    (fa : SameFibre p u a) (fb : SameFibre p u b) (hi : Independent a b) :
    ∃ (n : Triple) (F : MvPolynomial (Fin 2) ℤ),
      UnitsAt p n ∧ F.totalDegree ≤ 2 ∧ (pderiv 0 F).totalDegree ≤ 1 ∧
      ∀ r : Triple, Bounded h r → SameFibre p u r →
        n.x * r.x + n.y * r.y + n.z * r.z = 0 ∧ p ∣ eval (project r) F ∧
        (RegularAt p F r ∨ RegularAt p (pderiv 0 F) r) := by
  obtain ⟨n, s, t, _, hn, hc, hall⟩ := plane_quadratic hp hu hs ha hb fa fb hi
  refine ⟨n, equation u n s t, hn, equation_degree .., pderiv_equation_degree .., ?_⟩
  intro r hr fr
  obtain ⟨hd, hq⟩ := hall r hr fr
  exact ⟨hd, by rwa [eval_equation], regular_split hp hodd hc hq⟩

section Fibre

variable {P : ℕ} {A U V : Fin 3 → ℤ} {H : Fin 3 → ℕ} {c : (ZMod (P ^ 4))ˣ}

/-- View a site of a three-dimensional box as an integer triple. -/
def triple (v : Fin 3 → ℤ) : Triple := ⟨v 0, v 1, v 2⟩

/-- Quotients of the differences from the base site by the prime. -/
def displacement (P : ℕ) (U V : Fin 3 → ℤ) : Triple :=
  triple fun i => (V i - U i) / (P : ℤ)

/-- Absolute bounds for the three displacement coordinates. -/
def radii (P : ℕ) (H : Fin 3 → ℕ) : Triple :=
  triple fun i => (H i : ℤ) / (P : ℤ)

/-- The part of a unit fibre in the residue class of the base site `U`. -/
def InClass (A : Fin 3 → ℤ) (H : Fin 3 → ℕ) (c : (ZMod (P ^ 4))ˣ)
    (U V : Fin 3 → ℤ) : Prop :=
  V ∈ fibre A H c ∧ ∀ i, U i ≡ V i [ZMOD (P : ℤ)]

/-- Points in one residue class agree in any coordinate of length at most `P`. -/
theorem short_side_fixed (hU : U ∈ fibre A H c) (hV : InClass A H c U V)
    (i : Fin 3) (hi : H i ≤ P) : V i = U i := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (hV.2 i).dvd
  have hu := (mem_fibre.mp hU).1 i
  have hv := (mem_fibre.mp hV.1).1 i
  rw [abs_lt]
  omega

/-- Dropping a short coordinate embeds a fixed residue class into a two-variable
fibre at the original modulus. The new target is still a unit. -/
theorem short_side (hU : U ∈ fibre A H c) (i : Fin 3) (hi : H i ≤ P) :
    ∃ d : (ZMod (P ^ 4))ˣ, ∀ S : Finset (Fin 3 → ℤ),
      (∀ V ∈ S, InClass A H c U V) →
      S.card ≤ (fibre (A ∘ i.succAbove) (H ∘ i.succAbove) d).card := by
  have hsplit (W : Fin 3 → ℤ) (hw : W ∈ fibre A H c) :
      (W i : ZMod (P ^ 4)) * productMod (P ^ 4) (W ∘ i.succAbove) = (c : ZMod (P ^ 4)) := by
    have he := (mem_fibre.mp hw).2
    unfold productMod at he
    rw [Fin.prod_univ_succAbove _ i] at he
    exact he
  have hm := hsplit U hU
  have hu := hm.symm ▸ c.isUnit
  have hiu := isUnit_of_mul_isUnit_left hu
  have hd := isUnit_of_mul_isUnit_right hu
  refine ⟨hd.unit, fun S hS => Finset.card_le_card_of_injOn (fun V => V ∘ i.succAbove) ?_ ?_⟩
  · intro V hV
    have hv := hS V hV
    refine mem_fibre.mpr ⟨fun j => (mem_fibre.mp hv.1).1 _, ?_⟩
    apply hiu.mul_left_cancel
    have he := hsplit V hv.1
    rw [short_side_fixed hU hv i hi] at he
    exact he.trans hm.symm
  · intro V hV W hW he
    funext j
    by_cases hj : j = i
    · subst j
      exact (short_side_fixed hU (hS V hV) i hi).trans
        (short_side_fixed hU (hS W hW) i hi).symm
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      exact congrFun he k

theorem units_at_base (hp : P.Prime) (hU : U ∈ fibre A H c) :
    UnitsAt (P : ℤ) (triple U) := by
  have : Fact (1 < P) := ⟨hp.one_lt⟩
  apply unitsAt_of_product
  have hc : ((U 0 * U 1 * U 2 : ℤ) : ZMod (P ^ 4)) = c := by
    simpa only [productMod, Fin.prod_univ_three, Int.cast_mul] using (mem_fibre.mp hU).2
  let φ := ZMod.castHom (dvd_pow_self P (show 4 ≠ 0 by decide)) (ZMod P)
  have hne := (c.isUnit.map φ).ne_zero
  rw [← hc, map_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at hne
  exact hne

theorem displacement_spec (hp : P.Prime) (hU : U ∈ fibre A H c) (hV : InClass A H c U V) :
    Bounded (radii P H) (displacement P U V) ∧
    SameFibre (P : ℤ) (triple U) (displacement P U V) := by
  have hpos : 0 < (P : ℤ) := Int.natCast_pos.mpr hp.pos
  have he (i : Fin 3) : U i + (P : ℤ) * ((V i - U i) / (P : ℤ)) = V i := by
    rw [Int.mul_ediv_cancel' (hV.2 i).dvd, add_sub_cancel]
  have hd (i : Fin 3) : |(V i - U i) / (P : ℤ)| ≤ (H i : ℤ) / (P : ℤ) := by
    apply (Int.le_ediv_iff_mul_le hpos).mpr
    rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, Int.ediv_mul_cancel (hV.2 i).dvd]
    have hu := (mem_fibre.mp hU).1 i
    have hv := (mem_fibre.mp hV.1).1 i
    rw [abs_le]
    omega
  refine ⟨⟨hd 0, hd 1, hd 2⟩, ?_⟩
  have heq := (mem_fibre.mp hU).2.trans (mem_fibre.mp hV.1).2.symm
  simp only [SameFibre, displacement, triple, he, ← Int.natCast_pow]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  simpa only [Int.cast_mul, productMod, Fin.prod_univ_three] using heq

/-- Bounded volume implies the explicit smallness hypothesis, with no loss from
rounding up side lengths because we bound absolute differences. -/
theorem small_radii (hp : P.Prime) (hH : ∀ i, P ≤ H i) (hv : 6 * volume H < P ^ 4) :
    Small (P : ℤ) (radii P H) := by
  have hpos : 0 < (P : ℤ) := Int.natCast_pos.mpr hp.pos
  have h1 (i : Fin 3) : 1 ≤ (H i : ℤ) / (P : ℤ) := by
    rw [Int.le_ediv_iff_mul_le hpos, one_mul]
    exact Int.ofNat_le.mpr (hH i)
  have h2 (i : Fin 3) := Int.ediv_mul_le (H i) hpos.ne'
  have h3 (i : Fin 3) : 0 ≤ (H i : ℤ) / (P : ℤ) * P :=
    mul_nonneg (Int.ediv_nonneg (Int.natCast_nonneg _) hpos.le) hpos.le
  refine ⟨h1 0, h1 1, h1 2, ?_⟩
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hpos.le 3)
  have hm := mul_le_mul
    (mul_le_mul (h2 0) (h2 1) (h3 1) (Int.natCast_nonneg _))
    (h2 2) (h3 2) (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have h' : 6 * ((H 0 : ℤ) * H 1 * H 2) < (P : ℤ) ^ 4 := by
    simpa only [volume, Fin.prod_univ_three, Int.natCast_mul, Int.natCast_pow,
      Nat.cast_ofNat] using Int.ofNat_lt.mpr hv
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (show (0 : ℤ) ≤ 6 by decide)) h'
  simp only [radii, triple]
  convert hlt using 1 <;> ring

/-- The displacement `r` is a rational multiple of `d`, with the denominator
cleared. In applications we take `d` nonzero. -/
def OnLine (d r : Triple) : Prop :=
  ∃ m t : ℤ, m ≠ 0 ∧ m * r.x = t * d.x ∧ m * r.y = t * d.y ∧ m * r.z = t * d.z

/-- Exclude the zero direction. -/
def Direction (d : Triple) : Prop :=
  d.x ≠ 0 ∨ d.y ≠ 0 ∨ d.z ≠ 0

private theorem onLine_of_dependent {d : Triple} (h : Direction d) (hi : ¬ Independent d r) :
    OnLine d r := by
  simp only [Independent, normal, not_or, not_not, sub_eq_zero] at hi
  rcases h with hx | hy | hz
  · exact ⟨d.x, r.x, hx, mul_comm .., hi.2.2, by rw [mul_comm, ← hi.2.1, mul_comm]⟩
  · exact ⟨d.y, r.y, hy, by rw [mul_comm, ← hi.2.2, mul_comm], mul_comm .., hi.1⟩
  · exact ⟨d.z, r.z, hz, hi.2.1, by rw [mul_comm, ← hi.1, mul_comm], mul_comm ..⟩

/-- Section 12.2, finite reduction for an actual translated unit fibre.
If all sides have length at least `P` and six times the volume is below `P⁴`,
the displacements of one residue class lie on a line, or they lie on a plane
with unit normal coordinates. In the plane case each projection is a regular
zero of at least one of two polynomials of degrees at most two and one. -/
theorem fibre_cover (hp : P.Prime) (hodd : 2 < P) (hH : ∀ i, P ≤ H i)
    (hv : 6 * volume H < P ^ 4) (hU : U ∈ fibre A H c) :
    (∃ d : Triple, Direction d ∧ ∀ V, InClass A H c U V → OnLine d (displacement P U V)) ∨
    (∃ (n : Triple) (F : MvPolynomial (Fin 2) ℤ),
      UnitsAt P n ∧ F.totalDegree ≤ 2 ∧ (pderiv 0 F).totalDegree ≤ 1 ∧
      ∀ V, InClass A H c U V →
        let r := displacement P U V
        n.x * r.x + n.y * r.y + n.z * r.z = 0 ∧ (P : ℤ) ∣ eval (project r) F ∧
        (RegularAt P F r ∨ RegularAt P (pderiv 0 F) r)) := by
  by_cases hi : ∃ X Y, InClass A H c U X ∧ InClass A H c U Y ∧
      Independent (displacement P U X) (displacement P U Y)
  · right
    obtain ⟨X, Y, hX, hY, hi⟩ := hi
    obtain ⟨hx, fx⟩ := displacement_spec hp hU hX
    obtain ⟨hy, fy⟩ := displacement_spec hp hU hY
    obtain ⟨n, F, hn, hF, hD, hall⟩ := smooth_cover (Nat.prime_iff_prime_int.mp hp)
      (by omega) (units_at_base hp hU) (small_radii hp hH hv) hx hy fx fy hi
    refine ⟨n, F, hn, hF, hD, ?_⟩
    intro V hV
    obtain ⟨hr, fr⟩ := displacement_spec hp hU hV
    exact hall _ hr fr
  · left
    by_cases hd : ∃ X, InClass A H c U X ∧ Direction (displacement P U X)
    · obtain ⟨X, hX, hd⟩ := hd
      exact ⟨_, hd, fun V hV => onLine_of_dependent hd (fun h => hi ⟨X, V, hX, hV, h⟩)⟩
    · refine ⟨⟨1, 0, 0⟩, Or.inl (by decide), ?_⟩
      intro V hV
      have hz : ¬ Direction (displacement P U V) := fun h => hd ⟨V, hV, h⟩
      simp only [Direction, not_or, not_not] at hz
      exact ⟨1, 0, by decide, by simp [hz.1], by simp [hz.2.1], by simp [hz.2.2]⟩

end Fibre

end ModularHyperbolas.FourthPower
