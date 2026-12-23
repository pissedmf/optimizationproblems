module

public import BoxMoments.Projection.Content

/-!
# Removing the last coordinate coefficientwise

A polynomial period in the direction of a basis vector makes the
whole equation independent of that coordinate modulo the surviving
modulus. The scalar in this statement can itself be a polynomial.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods Obstruction Patch MvPolynomial

structure Slot where
  i : Triple → ℤ
  j : Triple → ℤ
  hi : i ∈ ({one,two,three} : Set (Triple → ℤ))
  hj : j ∈ ({one,two,three} : Set (Triple → ℤ))
  axis : ∃ x, i x = 1 ∧ j x = 0

def first : Slot := ⟨one,two,by simp,by simp,⟨(1,0,0),rfl,rfl⟩⟩
def second : Slot := ⟨two,three,by simp,by simp,⟨(0,1,0),rfl,rfl⟩⟩
def third : Slot := ⟨three,one,by simp,by simp,⟨(0,0,1),rfl,rfl⟩⟩

namespace Local

variable {m n : ℕ} {e : Edge m} {u v : ℤ}

theorem independent (h : (law e).Period n u v) {R : Type*} [CommRing R] (x y z : R) :
    (n:R) ∣ e.value (x+(u:R)*z) (y+(v:R)*z) - e.value x y := by
  obtain ⟨h₁,h₂,h₃⟩ := Law.period_iff.mp h
  have lift {a : ℤ} (hd : (n:ℤ) ∣ a) : (n:R) ∣ (a:R) := by
    simpa only [Int.cast_natCast] using Int.cast_dvd_cast (α := R) _ _ hd
  convert! dvd_add (dvd_add (dvd_mul_of_dvd_left (lift h₃) z)
    (dvd_mul_of_dvd_left (lift h₁) (z*(y+(v:R)*z))))
      (dvd_mul_of_dvd_left (lift h₂) (z*x)) using 1
  simp only [law,Edge.value,Int.cast_add,Int.cast_mul]
  ring

end Local

namespace Basis

variable {v : Triple} (D : Basis v) (s : Slot) {m n : ℕ} (e : Edge m)

def form (i : Triple → ℤ) : Form := C (i D.left)*X 0 + C (i D.right)*X 1

def equation := e.value (D.form s.i) (D.form s.j)

theorem linear (i : Triple → ℤ) : (D.form i).totalDegree ≤ 1 := by
  have term (z : ℤ) (k : Fin 2) : (C z*X k).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])
  exact (totalDegree_add _ _).trans (max_le (term _ _) (term _ _))

theorem degree : (D.equation s e).totalDegree ≤ 2 :=
  e.degree (D.linear _) (D.linear _)

theorem value {R : Type*} [CommRing R] (x y : R) :
    substitute x y (D.equation s e) =
      e.value ((s.i D.left:R)*x + (s.i D.right:R)*y)
        ((s.j D.left:R)*x + (s.j D.right:R)*y) := by
  simp only [equation,form,e.map,map_add,map_mul,substitute_C,substitute_first,substitute_second]

theorem onPlane (hd : n ∣ m) (h : (Local.law e).Period n (s.i v) (s.j v))
    {x : Triple} (hx : e.Solves (s.i x) (s.j x)) :
    satisfies n (D.equation s e) (D.project x) := by
  have he := Local.independent h
    (s.i D.left * (D.project x).1 + s.i D.right * (D.project x).2)
    (s.j D.left * (D.project x).1 + s.j D.right * (D.project x).2) (dot D.t x)
  simp only [Int.cast_id,D.inverse x _ s.hi,D.inverse x _ s.hj] at he
  rw [satisfies_iff,D.value]
  simp only [Int.cast_id]
  exact (dvd_sub_right ((Int.ofNat_dvd.mpr hd).trans hx)).mp he

end Basis

end BoxMoments.Projection
