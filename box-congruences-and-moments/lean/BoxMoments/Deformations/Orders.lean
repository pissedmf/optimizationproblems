module

public import BoxMoments.Deformations.Frobenius

/-!
# Scaling the partial coefficient comparison

The coordinates, coefficients and pole divisors are given after pullback.
The top-coefficient evaluations, the two orders in each minimum, their
difference and the pole budget all scale with the same exponent.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Deformations

open Poles

variable {F k α ι : Type*} [Field k] [Field F] [Algebra k F]
    {d : ι → ℕ} {D E : Problem k F α d} {e p n : ℕ}

structure Power (D E : Problem k F α d) (e : ℕ) where
  index : Fin D.s ≃ Fin E.s
  same : ∀ i, E.C.place (E.q (index i)) = D.C.place (D.q i)
  orders : ∀ i, E.m (index i) = e * D.m i
  poles : ∀ i, E.B i = e • D.B i
  coeff : E.c = fun t => (D.c t)^e
  coord : value E.b E.initial = fun i => (value D.b D.initial i)^e

namespace Power

theorem total (H : Power D E e) : ∑ j, E.m j = e * ∑ j, D.m j := by
  rw [← Equiv.sum_comp H.index E.m,mul_sum]
  exact sum_congr rfl fun i _ => H.orders i

variable [Fintype ι] [DecidableEq ι]

theorem cost (H : Power D E e) (he : 0 < e) (J : Finset ι) :
    E.data.cost d J = e * D.data.cost d J := by
  rw [Geometry.Contacts.cost,Geometry.Contacts.cost,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change d i * Curve.degree (E.B i) = e * (d i * Curve.degree (D.B i))
  rw [H.poles,degree he,mul_left_comm]

variable [ExpChar F p] (H : Power D E (p^n))

include H in
theorem evaluation (J : Finset ι) :
    E.eval J E.initial = (D.eval J D.initial)^(p^n) := by
  rw [Problem.eval,H.coeff,H.coord,after]
  rfl

include H in
theorem truncated (hp : p.Prime) (J : Finset ι) (i : Fin D.s) :
    E.data.Z J (H.index i) = p^n * D.data.Z J i := by
  change (E.C.place (E.q (H.index i))).cap (E.m (H.index i)) (E.eval J E.initial) =
    _ * (D.C.place (D.q i)).cap (D.m i) (D.eval J D.initial)
  rw [H.orders,H.same,H.evaluation,cap (pow_pos hp.pos _)]

include H in
theorem difference (hp : p.Prime) (J : Finset ι) :
    E.data.degree J = p^n * D.data.degree J := by
  change ∑ i : Fin E.s, (E.m i - E.data.Z J i) =
    p^n * ∑ i : Fin D.s, (D.m i - D.data.Z J i)
  rw [← Equiv.sum_comp H.index (fun i : Fin E.s => E.m i - E.data.Z J i),mul_sum]
  exact sum_congr rfl fun i _ => by rw [H.orders,H.truncated hp,Nat.mul_sub]

include H in
theorem class_eq (hp : p.Prime) (J : Finset ι) :
    ((E.data.cost d J):ℝ) - E.data.degree J =
      ((p^n:ℕ):ℝ) * (((D.data.cost d J):ℝ) - D.data.degree J) := by
  rw [H.cost (pow_pos hp.pos _),H.difference hp,mul_sub,Nat.cast_mul,Nat.cast_mul]

end Power

end BoxMoments.Deformations
