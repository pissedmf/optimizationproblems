module

public import BoxMoments.Local.Scaling

/-!
# The centred patch identity over the integers

At z = (x,y) the numerator of the target is T = cy + dx. Multiplying
the patch equation by xy avoids taking any inverses in the polynomial
ring, and retains the full prime-power precision.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Pairing.Local

open Patch

variable {q h H K D A : ℕ} {c d : ZMod q} {z : ℤ × ℤ}

def residual (c d : ℤ) (z : ℤ × ℤ) (P Q : ℤ[X]) :=
  C (c*z.2^2) * centred P + C (d*z.1^2) * centred Q +
    C (num c d z) * (centred P * centred Q)

theorem centred_identity (W : Witness c d H K h D A z) :
    residual c.val d.val z W.P W.Q =
    C (num c.val d.val z - (phase c d z).val * (z.1*z.2)) * (W.P * W.Q) -
      C (z.1*z.2) * substitute W.P W.Q (curve c d (phase c d z)) := by
  have hx : W.P.eval 0 = z.1 := congrArg Prod.fst W.base
  have hy : W.Q.eval 0 = z.2 := congrArg Prod.snd W.base
  have hc (n : ℕ) : ((n : ℤ) : ℤ[X]) = C (n : ℤ) := by simp
  simp only [residual,centred,hx,hy,curve,map_add,map_mul,map_sub,substitute_first,
    substitute_second,substitute_C,num,map_pow,hc]
  ring

theorem residual_dvd [NeZero q] (W : Witness c d H K h D A z)
    (hx : IsUnit (z.1 : ZMod q)) (hy : IsUnit (z.2 : ZMod q)) (j : ℕ) :
    (q : ℤ) ∣ (residual c.val d.val z W.P W.Q).coeff j := by
  have ht : (q : ℤ) ∣ num c.val d.val z - (phase c d z).val * (z.1*z.2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,num_congruence hx hy,
      Int.cast_mul,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [centred_identity W,coeff_sub,coeff_C_mul,coeff_C_mul]
  exact dvd_sub (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_right (identity_iff.mp W.main j) _)

def factorP (c d : ℤ) (z : ℤ × ℤ) (P : ℤ[X]) :=
  C (d*z.1^2) + C (num c d z) * centred P

def factorQ (c d : ℤ) (z : ℤ × ℤ) (Q : ℤ[X]) :=
  C (c*z.2^2) + C (num c d z) * centred Q

theorem multiply (c d : ℤ) (z : ℤ × ℤ) (P Q : ℤ[X]) :
    factorP c d z P * factorQ c d z Q =
      C ((d*z.1^2)*(c*z.2^2)) + C (num c d z) * residual c d z P Q := by
  unfold factorP factorQ residual
  rw [map_mul C (d*z.1^2)]
  ring

theorem product_precision [NeZero q] (W : Witness c d H K h D A z)
    (hx : IsUnit (z.1 : ZMod q)) (hy : IsUnit (z.2 : ZMod q))
    {p s : ℕ} (hz : Exact p s (num c.val d.val z)) (i : ℕ) (hi : 0 < i) :
    (p : ℤ)^(s+ord p q) ∣
      (factorP c.val d.val z W.P * factorQ c.val d.val z W.Q).coeff i := by
  rw [multiply,coeff_add,coeff_C,ite_eq_right hi.ne',zero_add,coeff_C_mul,pow_add]
  exact mul_dvd_mul hz.1 ((ord_dvd _ _).trans (residual_dvd W hx hy _))

end BoxMoments.Pairing.Local
