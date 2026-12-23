module

public import BoxMoments.Triangles.Shape

/-!
# One input ratio per target on a cancelled cube

Clearing the reciprocal equation and dividing by its first
input leaves the second input multiplied by the target.
One fixed digit of that input therefore suffices.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.CubeRatios

variable {p : ℕ} {a b t x y u v : ℤ}

def EqualAt (m : ℕ) (a b t x y : ℤ) :=
  (m:ℤ) ∣ a*y+b*x-t*x*y

def tag (p : ℕ) (x y : ℤ) := (y:ZMod (p^2))*(x:ZMod (p^2))⁻¹

theorem tag_mul (hx : IsUnit (x:ZMod (p^2))) (y : ℤ) :
    tag p x y * x = (y:ZMod (p^2)) := by
  rw [tag,mul_assoc,mul_comm _ (x:ZMod (p^2)),ZMod.mul_inv_of_unit _ hx,mul_one]

theorem tag_unit (hx : IsUnit (x:ZMod (p^2))) (hy : IsUnit (y:ZMod (p^2))) :
    IsUnit (tag p x y) := by
  exact isUnit_of_mul_isUnit_left ((tag_mul hx y).symm ▸ hy)

theorem EqualAt.down {n m : ℕ} (h : EqualAt m a b t x y) (hd : n ∣ m) :
    EqualAt n a b t x y := (Int.ofNat_dvd.mpr hd).trans h

theorem EqualAt.cast {m : ℕ} (h : EqualAt m a b t x y) :
    (a:ZMod m)*y+b*x = (t:ZMod m)*x*y := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,sub_eq_zero] using he

theorem EqualAt.tag_eq (h : EqualAt (p^2) a b t x y)
    (hx : IsUnit (x:ZMod (p^2))) : (a:ZMod (p^2))*tag p x y+b = (t:ZMod (p^2))*y := by
  apply hx.mul_left_cancel
  linear_combination h.cast + (a:ZMod (p^2))*tag_mul hx y

theorem one_tag (h : EqualAt (p^2) a b t x y) (h' : EqualAt (p^2) a b t u v)
    (ha : IsUnit (a:ZMod (p^2))) (hx : IsUnit (x:ZMod (p^2))) (hu : IsUnit (u:ZMod (p^2)))
    (ht : (p:ℤ) ∣ t) (hy : (p:ℤ) ∣ y-v) : tag p x y = tag p u v := by
  have he : (↑(p^2):ℤ) ∣ t*(y-v) := by rw [Nat.cast_pow,sq]; exact mul_dvd_mul ht hy
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
  rw [Int.cast_mul,Int.cast_sub] at hv
  apply ha.mul_left_cancel
  linear_combination h.tag_eq hx - h'.tag_eq hu + hv

end BoxMoments.CubeRatios
