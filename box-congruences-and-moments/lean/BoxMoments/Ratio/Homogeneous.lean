module

public import BoxMoments.Ratio.RootCount

/-!
# Homogeneous evaluation and the affine root obtained by division
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Pairing.Local.Ratio

def hom {R : Type*} [CommRing R] (P : ℤ[X]) (a b : R) :=
  ∑ i ∈ range (P.natDegree+1), (P.coeff i : R) * a^i * b^(P.natDegree-i)

theorem hom_scale {R : Type*} [CommRing R] (P : ℤ[X]) (t a b : R) :
    hom P (t*a) (t*b) = t^P.natDegree * hom P a b := by
  unfold hom
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : t^P.natDegree = t^i * t^(P.natDegree-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [mul_pow,mul_pow,he]
  ring

theorem hom_cast {R : Type*} [CommRing R] (P : ℤ[X]) (x y : ℤ) :
    ((hom P x y : ℤ) : R) = hom P (x : R) y := by
  simp [hom,Int.cast_sum]

theorem hom_eval {R : Type*} [CommRing R] (P : ℤ[X]) (x y : R) :
    hom P (x*y) y = (P.map (Int.castRingHom R)).eval x * y^P.natDegree := by
  have he : hom P x (1 : R) = (P.map (Int.castRingHom R)).eval x := by
    rw [eval_map,eval₂_eq_sum_range]
    simp [hom]
  rw [← he,mul_comm _ (y^P.natDegree),← hom_scale,mul_one,mul_comm y x]

variable {p i j d : ℕ} {x y : ℤ} {P : ℤ[X]} {z w : ℤ × ℤ}

theorem root_of_hom (hp : p.Prime) (hy : Regular p y)
    (h : (p : ℤ)^j ∣ hom P x y) {t : ℤ} (ht : (p : ℤ)^j ∣ x-t*y) :
    Root P p j t := by
  rw [← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,hom_cast] at h
  have hh := of_dvd _ ht
  rw [Int.cast_mul] at hh
  rw [hh,hom_eval] at h
  rw [root_iff]
  exact ((hy.cast hp j).pow _).mul_right_cancel (h.trans (zero_mul _).symm)

def approx (p j d : ℕ) (z : ℤ × ℤ) : ℤ :=
  ((((p : ℤ)^d*z.1 : ℤ) : ZMod (p^j)) * (z.2 : ZMod (p^j))⁻¹).val

theorem approx_spec (hp : p.Prime) (hy : Regular p z.2) :
    (p : ℤ)^j ∣ (p : ℤ)^d*z.1 - approx p j d z*z.2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [← cast_eq_iff,Int.cast_mul (approx _ _ _ _),approx,Int.cast_natCast,
    ZMod.natCast_zmod_val,mul_assoc,ZMod.inv_mul_of_unit _ (hy.cast hp _),mul_one]

theorem eval_at_zero (hx : Root P p i x) (hh : (p : ℤ)^i ∣ x) :
    (p : ℤ)^i ∣ P.coeff 0 := by
  rw [root_iff] at hx
  rw [← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd] at hh ⊢
  rw [hh,← coeff_zero_eq_eval_zero,coeff_map,Int.coe_castRingHom] at hx
  exact hx

theorem exact_val (hp : p.Prime) (hx : x ≠ 0) : Exact p (ord p x.natAbs) x := by
  have he := exact_ord hp (Int.natAbs_pos.mpr hx)
  simp only [Exact,← Int.natCast_pow,Int.natCast_dvd,Int.natAbs_natCast] at he ⊢
  exact he

theorem offset_bound (hp : p.Prime) (h0 : P.coeff 0 ≠ 0)
    (hj : ord p (P.coeff 0).natAbs < j) (hy : Regular p z.2)
    (hx : Root P p j (approx p j d z)) : d ≤ ord p (P.coeff 0).natAbs := by
  by_contra! h
  let b := ord p (P.coeff 0).natAbs + 1
  have ha := approx_spec (j := j) (d := d) hp hy
  have ht := (pow_dvd_pow (p : ℤ) hj).trans ha
  have hu := dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) h) z.1
  have hv := (dvd_sub_right hu).mp ht
  have he : (p : ℤ)^b ∣ approx p j d z := by
    rw [← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply (hy.cast hp b).mul_right_cancel
    rw [zero_mul,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_pow]
    exact hv
  exact (exact_val hp h0).2 (eval_at_zero (hx.down hj) he)

end BoxMoments.Pairing.Local.Ratio
