module

public import BoxMoments.Separate.Loss

/-!
# Two different lines at the first lost digit

Each identity holds coefficientwise, in particular when T is the
indeterminate over the integers. Both errors are divisible by p⁶.
-/

@[expose] public section

namespace BoxMoments.Separate

variable {R : Type*} [CommRing R]

def residual (d t x y : R) := y+d*x-t*x*y

theorem first_line (p T : R) :
    residual (p^2-1) (p^2) (1+(1-p^2)*p^2*T) (1+p^2*T) = p^6 * (-(1-p^2)*T^2) := by
  unfold residual
  ring

theorem second_line (p T : R) :
    residual (-(p^2-1)) (2-p^2) (1+(p^2-1)*p^3*T) (1+p^3*T) =
      p^6 * (-(2-p^2)*(p^2-1)*T^2) := by
  unfold residual
  ring

theorem two_lines (p T : R) (hp : p^6 = 0) :
    residual (p^2-1) (p^2) (1+(1-p^2)*p^2*T) (1+p^2*T) = 0 ∧
    residual (-(p^2-1)) (2-p^2) (1+(p^2-1)*p^3*T) (1+p^3*T) = 0 := by
  rw [first_line,second_line,hp,zero_mul,zero_mul]
  exact ⟨rfl,rfl⟩

end BoxMoments.Separate
