module

public import BoxMoments.Periods.System

/-!
# Expansion in the coordinate along the period

Divide the nonconstant terms by the cut before solving for the
constant term. The quotient of a direction coefficient is a unit
at every prime of the complementary modulus.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods

def residual (m : ℕ) (z : ℤ) := z / (cut m z:ℤ)

theorem recover (m : ℕ) (z : ℤ) : (cut m z:ℤ)*residual m z = z :=
  Int.mul_ediv_cancel' (cut_int _ _)

theorem residual_unit {m p : ℕ} (hm : 0 < m) (z : ℤ)
    (hp : p.Prime) (hd : p ∣ rest m z) : IsUnit (residual m z : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  apply isUnit_iff_ne_zero.mpr
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,residual,
    Int.natAbs_ediv_of_dvd (cut_int _ _),Int.natAbs_natCast]
  exact Patch.excludes hp
    (Nat.coprime_div_gcd_div_gcd (Nat.pos_of_dvd_of_pos (cut_dvd _ _) hm)) hd

variable {R : Type*} [CommRing R] {m : ℕ}

theorem recover_cast (m : ℕ) (z : ℤ) : (cut m z:R)*residual m z = z := by
  simpa only [Int.cast_mul,Int.cast_natCast] using
    congrArg (fun k : ℤ => (k:R)) (recover m z)

def Edge.slope (e : Edge m) (a : ℤ) (w : R) :=
  (residual m a : R)*(e.A+(e.C:R)*w)

theorem Edge.expand (e : Edge m) (a c : ℤ) (u v w : R) :
    e.value ((c:R)*u+(a:R)*v) w =
    e.value ((c:R)*u) w + (cut m a:R)*(e.slope a w*v) := by
  unfold value slope
  linear_combination -((e.A:R)+(e.C:R)*w)*v * (recover_cast (R := R) m a)

namespace Frame.System

variable {S : Frame} (J : System S) (D : Axes)

def slope (u : R) :=
  (residual S.T (S.middle D.a D.b) : R) +
  (rest S.T (S.middle D.a D.b) : R)*J.C*((D.a:R)*D.d+(D.b:R)*D.c)*u

def bend : ℤ := (rest S.T (S.middle D.a D.b) : ℤ)*J.C*D.b

theorem expand (u v : R) :
    J.core.value (D.first u v) (D.second u v) =
      J.core.value ((D.c:R)*u) ((D.d:R)*u) +
        (mid S D:R)*(J.slope D u*v + (D.a:R)*J.bend D*v^2) := by
  have ht : (mid S D:R)*(rest S.T (S.middle D.a D.b) : R) = S.T := by
    rw [mid,← Nat.cast_mul,cut_rest]
  have hc := recover_cast (R := R) S.T (S.middle D.a D.b)
  conv_rhs at hc => rw [middle,Int.cast_add,Int.cast_mul,Int.cast_mul]
  simp only [Edge.value,core,Axes.first,Axes.second,slope,bend,Int.cast_mul,Int.cast_natCast]
  unfold mid at ht ⊢
  linear_combination -v * hc -
    (J.C:R)*(((D.a:R)*D.d+(D.b:R)*D.c)*u*v+(D.a:R)*D.b*v^2)*ht

end Frame.System

end BoxMoments.Periods
