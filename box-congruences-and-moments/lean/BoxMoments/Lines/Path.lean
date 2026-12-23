module

public import BoxMoments.Lines.Group

/-!
# Restricting an edge to an integral line
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Lines

open Periods Patch

def path (a v : Triple) (t : ℤ) : Triple :=
  (one a + one v*t,two a + two v*t,three a + three v*t)

def linear (a v x s : ℤ) : ℤ[X] := C (a+v*x) + C (v*s)*X

theorem degree (a v x s : ℤ) : (linear a v x s).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_C]; decide
  exact (natDegree_mul_le).trans (by rw [natDegree_C,natDegree_X,zero_add])

theorem value (a v x s : ℤ) :
    linear a v x s = (a:ℤ[X])+(v:ℤ[X])*((x:ℤ[X])+(s:ℤ[X])*X) := by
  have ci (k : ℤ) : C k = (k:ℤ[X]) := map_intCast (C : ℤ →+* ℤ[X]) k
  simp only [linear,ci,Int.cast_add,Int.cast_mul]
  ring

theorem recover {T : Finset ℤ} {y : ℤ} (a v x : ℤ) (hy : y ∈ T) :
    (linear a v x (step T x)).eval (reindex T x y) = a+v*y := by
  simp only [linear,eval_add,eval_mul,eval_X,eval_C]
  linear_combination v * recover_node hy x

variable {m : ℕ} (e : Edge m) (a b u v : ℤ)

def slope := e.A*u + e.B*v + e.C*(a*v + b*u)

theorem quad_eq {R : Type*} [CommRing R] (t : R) :
    quad (e.value a b) (slope e a b u v) (e.C*u*v) t =
      e.value ((a:R)+(u:R)*t) ((b:R)+(v:R)*t) := by
  simp only [quad,slope,Edge.value,Int.cast_id,Int.cast_add,Int.cast_mul]
  ring

theorem restrict_edge {T : Finset ℤ} {x z : ℤ} (hm : 0 < m)
    (hz : e.Solves (a+u*z) (b+v*z))
    (ht : ∀ y ∈ T, e.Solves (a+u*y) (b+v*y)) (hx : x ∈ T)
    (hh : ∀ y ∈ T, cut m (y-z) = cut m (x-z)) :
    e.Solves (linear a u x (step T x)) (linear b v x (step T x)) := by
  have hu : (m:ℤ) ∣ quad (e.value a b) (slope e a b u v) (e.C*u*v) z := by
    rw [quad_eq]
    exact hz
  have hv (y : ℤ) (hy : y ∈ T) :
      (m:ℤ) ∣ quad (e.value a b) (slope e a b u v) (e.C*u*v) y := by
    rw [quad_eq]
    exact ht _ hy
  have he := identity hm hu hv hx hh (X : ℤ[X])
  rw [quad_eq] at he
  rw [value,value]
  exact he

end BoxMoments.Lines
