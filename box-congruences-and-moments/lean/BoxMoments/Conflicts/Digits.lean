module

public import BoxMoments.Conflicts.Levels

/-!
# Target valuations from additive orders

Only the truncated depth is read. A digit above the known depth
is used only when it belongs to the modulus.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Conflicts

open Finset Triples Adelic Pairing Cycles

variable {q p a h : ℕ} [NeZero q] {z : ZMod q}

theorem depth_order (p : ℕ) (z : ZMod q) :
    (depth z).factorization p + exponent p z = q.factorization p := by
  have hd : depth z * addOrderOf z = q := by
    rw [conductor]
    exact Nat.mul_div_cancel' (depth_dvd _)
  have he := congrArg (fun n : ℕ => n.factorization p) hd
  simpa only [Nat.factorization_mul (depth_pos z).ne' (addOrderOf_pos z).ne',
    add_apply,exponent] using he

theorem vanish (hp : p.Prime) (he : q.factorization p = a)
    (ht : h ≤ a - exponent p z) : red (p^h) z = 0 := by
  have hv := depth_order p z
  exact red_zero ((hp.pow_dvd_iff_le_factorization (depth_pos z).ne').mpr (by omega))

theorem divides (hp : p.Prime) (he : q.factorization p = a)
    (ht : h ≤ a - exponent p z) : p^h ∣ z.val :=
  (ZMod.natCast_eq_zero_iff _ _).mp (vanish hp he ht)

theorem not_divides (hp : p.Prime) (he : q.factorization p = a) (ha : h ≤ a)
    (ht : a - exponent p z < h) : ¬p^h ∣ z.val := by
  intro h'
  have hv := depth_order p z
  have hd : p^h ∣ depth z := Nat.dvd_gcd
    ((hp.pow_dvd_iff_le_factorization (NeZero.ne _)).mpr (he.symm ▸ ha)) h'
  have hh := (hp.pow_dvd_iff_le_factorization (depth_pos _).ne').mp hd
  omega

theorem digit_unit (hp : p.Prime) (ha : 0 < a) (he : q.factorization p = a)
    (ht : exponent p z = a) : IsUnit ((z.val:ℤ):ZMod p) := by
  rw [Int.cast_natCast,ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp.coprime_iff_not_dvd]
  simpa only [pow_one] using not_divides (z := z) hp he (show 1 ≤ a from ha) (by omega)

theorem digit_one (hp : p.Prime) (ha : 2 ≤ a) (he : q.factorization p = a)
    (ht : a - exponent p z = 1) :
    ∃ w : ℤ, (z.val:ℤ) = (p:ℤ)*w ∧ IsUnit (w:ZMod p) := by
  have hd : p ∣ z.val := by simpa using divides (z := z) hp he (show 1 ≤ _ from ht.ge)
  obtain ⟨w,hw⟩ := hd
  refine ⟨w,by rw [hw,Nat.cast_mul],?_⟩
  rw [Int.cast_natCast,ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp.coprime_iff_not_dvd]
  intro hw'
  apply not_divides (z := z) hp he ha (by omega)
  rw [hw,sq]
  exact Nat.mul_dvd_mul_left p hw'

end BoxMoments.Conflicts
