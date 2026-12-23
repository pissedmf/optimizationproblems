module

public import BoxMoments.Pairing.Orient
public import BoxMoments.Arithmetic.Necessity

/-!
# Local units at positive depth

After reduction to the joint conductor, a target divisible by a prime
forces both summands to be units there. This is valid for composite
divisors of the target gcd as well.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing

variable {q a b p : ℕ} [NeZero q] {c d : ZMod q}

def Full (c d : ZMod q) := Nat.lcm (addOrderOf c) (addOrderOf d) = q

omit [NeZero q] in
theorem Full.symm (h : Full c d) : Full d c :=
  (Nat.lcm_comm _ _).trans h

omit [NeZero q] in
theorem Full.neg (h : Full c d) : Full c (-d) := by
  rw [Full, addOrderOf_neg]
  exact h

omit [NeZero q] in
theorem Full.reciprocal (h : Full c d) {x y : ℤ}
    (hx : IsUnit (x : ZMod q)) (hy : IsUnit (y : ZMod q)) :
    Full (BoxMoments.reciprocal c x) (BoxMoments.reciprocal d y) := by
  rw [Full,reciprocal_order c hx,reciprocal_order d hy]
  exact h

theorem red_zero_order (h : a ∣ q) (hc : red a c = 0) : addOrderOf c ∣ q / a := by
  rw [order_dvd_iff_val (Nat.div_dvd_of_dvd h),Nat.div_div_self h (NeZero.ne _)]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc

theorem Full.no_common (h : Full c d) (hp : 1 < p) (hd : p ∣ q)
    (hc : red p c = 0) (hd' : red p d = 0) : False := by
  have hm := Nat.lcm_dvd (red_zero_order hd hc) (red_zero_order hd hd')
  rw [show Nat.lcm (addOrderOf c) (addOrderOf d) = q from h] at hm
  have hpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hd) (by omega)
  exact (Nat.div_lt_self (NeZero.pos _) hp).not_ge (Nat.le_of_dvd hpos hm)

theorem Full.unit (h : Full c d) (ha : a ∣ depth (c+d)) : IsUnit (red a c) := by
  rw [red,ZMod.isUnit_iff_coprime]
  by_contra hc
  obtain ⟨p,hp,hpc,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hh := hpa.trans ha
  have hz : red p c = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpc
  apply h.no_common hp.one_lt (hh.trans (depth_dvd _)) hz
  exact neg_eq_zero.mp ((match_add hh).symm.trans hz)

theorem Full.units (h : Full c d) (ha : a ∣ depth (c+d)) :
    IsUnit (red a c) ∧ IsUnit (red a d) :=
  ⟨h.unit ha,h.symm.unit (by rwa [add_comm])⟩

theorem Full.minus_units (h : Full c d) (ha : a ∣ depth (c-d)) :
    IsUnit (red a c) ∧ IsUnit (red a d) := by
  have hc := h.neg.unit (a := a) (by rwa [← sub_eq_add_neg])
  exact ⟨hc,(match_sub ha) ▸ hc⟩

theorem red_reciprocal (h : a ∣ q) (c : ZMod q) {x : ℤ} (hx : IsUnit (x : ZMod q)) :
    red a (reciprocal c x) = reciprocal (red a c) x := by
  rw [red_eq h,red_eq h,reduce_reciprocal h c hx]

omit [NeZero q] in
theorem red_input (h : a ∣ q) {x : ℤ} (hx : IsUnit (x : ZMod q)) :
    IsUnit (x : ZMod a) := by
  simpa only [map_intCast] using hx.map (ZMod.castHom h (ZMod a))

theorem coefficient_unit (h : a ∣ q) {x : ℤ} (hx : IsUnit (x : ZMod q))
    (hu : IsUnit (red a (reciprocal c x))) : IsUnit (red a c) := by
  rw [red_reciprocal h _ hx,reciprocal] at hu
  have hh := hu.mul (red_input h hx)
  rwa [mul_assoc,ZMod.inv_mul_of_unit _ (red_input h hx),mul_one] at hh

theorem input_label (h : a ∣ q) (hu : IsUnit (red a c)) {x y : ℤ}
    (hx : IsUnit (x : ZMod q)) (hy : IsUnit (y : ZMod q)) :
    red a (reciprocal c x) = red a (reciprocal c y) ↔ (a : ℤ) ∣ y - x := by
  rw [red_reciprocal h _ hx, red_reciprocal h _ hy,
    reciprocal_eq_iff _ (red_input h hx) (red_input h hy), conductor_unit hu]

end BoxMoments.Pairing
