module

public import BoxMoments.Analysis.Equivalence
public import BoxMoments.Arithmetic.Necessity

/-!
# Exact reduction of a reciprocal moment to a common multiple of its orders

Every coefficient is divided by q/r before passing from modulus q to r.
This preserves the entire collision relation, even with complex weights.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Compress

variable {q r : ℕ} [NeZero q]

def divided (r : ℕ) (c : ZMod q) : ZMod q := ↑(c.val / (q/r))

def coeff (h : r ∣ q) (c : ZMod q) : ZMod r := ZMod.castHom h _ (divided r c)

theorem recover (hr : r ∣ q) {c : ZMod q} (hc : addOrderOf c ∣ r) :
    (↑(q/r) : ZMod q) * divided r c = c := by
  rw [divided,← Nat.cast_mul,Nat.mul_div_cancel' ((order_dvd_iff_val hr c).mp hc),
    ZMod.natCast_zmod_val]

theorem zero_iff (hr : r ∣ q) (t : ZMod q) :
    (↑(q/r) : ZMod q) * t = 0 ↔ ZMod.castHom hr (ZMod r) t = 0 := by
  have hq := NeZero.pos q
  have hr' := Nat.pos_of_dvd_of_pos hr hq
  have hg := Nat.div_pos (Nat.le_of_dvd hq hr) hr'
  have hz : q ∣ q/r * t.val ↔ r ∣ t.val := by
    conv_lhs => lhs; rw [← Nat.div_mul_cancel hr]
    exact Nat.mul_dvd_mul_iff_left hg
  rw [← ZMod.natCast_zmod_val t,← Nat.cast_mul,map_natCast,
    ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
  exact hz

theorem mul_iff (hr : r ∣ q) (s t : ZMod q) :
    (↑(q/r) : ZMod q) * s = ↑(q/r) * t ↔
    ZMod.castHom hr (ZMod r) s = ZMod.castHom hr (ZMod r) t := by
  rw [← sub_eq_zero,← mul_sub,zero_iff hr,map_sub,sub_eq_zero]

theorem order (hr : r ∣ q) {c : ZMod q} (hc : addOrderOf c ∣ r) :
    addOrderOf (coeff hr c) = addOrderOf c := by
  have eq (n : ℕ) : addOrderOf c ∣ n ↔ addOrderOf (coeff hr c) ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,addOrderOf_dvd_iff_nsmul_eq_zero]
    conv_lhs => lhs; arg 2; rw [← recover hr hc]
    rw [← mul_smul_comm,zero_iff hr,map_nsmul]
    rfl
  exact Nat.dvd_antisymm ((eq _).mp dvd_rfl) ((eq _).mpr dvd_rfl)

variable {ι : Type*} [Fintype ι]

theorem relation (hr : r ∣ q) {c : ι → ZMod q} (hc : ∀ i, addOrderOf (c i) ∣ r)
    {x y : ι → ℤ} (hx : ∀ i, IsUnit (x i : ZMod q)) (hy : ∀ i, IsUnit (y i : ZMod q)) :
    total (fun i => reciprocal (c i)) x = total (fun i => reciprocal (c i)) y ↔
    total (fun i => reciprocal (coeff hr (c i))) x =
      total (fun i => reciprocal (coeff hr (c i))) y := by
  let z := fun i => reciprocal (divided r (c i))
  have h (t : ι → ℤ) : (↑(q/r) : ZMod q) * total z t =
      total (fun i => reciprocal (c i)) t := by
    rw [total,total,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold z
    rw [reciprocal,← mul_assoc,recover hr (hc i)]
    rfl
  have hp (t : ι → ℤ) (ht : ∀ i, IsUnit (t i : ZMod q)) :
      ZMod.castHom hr (ZMod r) (total z t) =
        total (fun i => reciprocal (coeff hr (c i))) t := by
    rw [total,total,map_sum]
    exact sum_congr rfl fun i _ => reduce_reciprocal hr _ (ht i)
  rw [← h x,← h y,mul_iff hr,hp x hx,hp y hy]

theorem mixed_eq [DecidableEq ι] [NeZero r] (hr : r ∣ q) {c : ι → ZMod q}
    (hc : ∀ i, addOrderOf (c i) ∣ r) {s : ι → Finset ℤ}
    (hs : ∀ i, ∀ x ∈ s i, IsUnit (x : ZMod q)) (w : ι → ℤ → ℂ) :
    mixed s (fun i => reciprocal (c i)) w =
      mixed s (fun i => reciprocal (coeff hr (c i))) w := by
  rw [mixed_profile,mixed_profile]
  exact profile_equiv _ _ _ _ fun x hx y hy =>
    relation hr hc (fun i => hs i _ (mem_box.mp hx i)) (fun i => hs i _ (mem_box.mp hy i))

end BoxMoments.Compress
