module

public import BoxMoments.Triangles.Quadratic

/-!
# Which of the two degrees doubles?

At an outer edge the product of leading coefficients contains
exactly one prime factor. The next coefficient constrains the
quotient after removal of that factor.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Periods.Edge

variable {m p : ℕ} {e : Edge m} {P Q : ℤ[X]}

structure Raised (e : Edge m) (p : ℕ) (P Q : ℤ[X]) : Prop where
  degree : Q.natDegree = P.natDegree+P.natDegree
  divides : p ∣ Q.leadingCoeff.natAbs
  lower : ¬p ∣ P.leadingCoeff.natAbs
  equation : ∀ {c v : ℤ}, e.C = (p:ℤ)*c → Q.leadingCoeff = (p:ℤ)*v →
    (e.B:ZMod p)^2*v = (c:ZMod p)*e.A*(P.leadingCoeff:ZMod p)^2

theorem raise_pair (h : e.Mixed p p) (hm : m = p^2)
    (hp : 0 < P.natDegree) (hs : e.Solves P Q)
    (ht : ¬p^2 ∣ P.leadingCoeff.natAbs*Q.leadingCoeff.natAbs)
    (hd : p ∣ Q.leadingCoeff.natAbs) : e.Raised p P Q := by
  obtain ⟨c,he,hc⟩ := h.factor
  have hl : ¬p ∣ P.leadingCoeff.natAbs :=
    fun hu => ht (by rw [sq]; exact Nat.mul_dvd_mul hu hd)
  have hh : ¬p^2 ∣ Q.leadingCoeff.natAbs := fun hu => ht (dvd_mul_of_dvd_right hu _)
  have hv := (high_forces hs hm he hh).antisymm (low_forces hs hm he hp hc h.prime hl)
  exact ⟨hv,hd,hl,fun he' hu => relation hs hm h.prime he' hp hv hu⟩

theorem shapes (h : e.Mixed p p) (hm : m = p^2)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) (hs : e.Solves P Q)
    (ht : ¬p^2 ∣ P.leadingCoeff.natAbs*Q.leadingCoeff.natAbs) :
    e.Raised p P Q ∨ e.swap.Raised p Q P := by
  have hd := h.price (hm.trans (sq _)) h.prime.pos
    (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) hp hq hs
  rcases h.prime.dvd_mul.mp hd with hd|hd
  · rw [mul_comm P.leadingCoeff.natAbs] at ht
    exact Or.inr (raise_pair h.reverse hm hq ((e.swap_iff _ _).mpr hs) ht hd)
  exact Or.inl (raise_pair h hm hp hs ht hd)

end BoxMoments.Periods.Edge

namespace BoxMoments.Periods.Triangle.Record

variable {T : Triangle} {E : Points} {p r s X Y Z d : ℕ}

theorem shapes (U : Record T E d p r s X Y Z) (h : T.Cubes p r s) :
    (T.left.Raised s U.V.X U.V.Z ∧ T.right.Raised r U.V.Y U.V.Z) ∨
    (T.left.swap.Raised s U.V.Z U.V.X ∧ T.right.swap.Raised r U.V.Z U.V.Y) := by
  have hl := Edge.shapes h.left h.L U.moves.x U.moves.z U.V.left
    (fun hh => (U.outer_digits h).1 (by
      unfold total
      rw [mul_right_comm]
      exact dvd_mul_of_dvd_left hh _))
  have hr := Edge.shapes h.right h.R U.moves.y U.moves.z U.V.right
    (fun hh => (U.outer_digits h).2 (by
      unfold total
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right hh _))
  have he := U.equal_degree h
  have hp := U.moves.x
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · exact Or.inl ⟨hl,hr⟩
  · have := hl.degree
    have := hr.degree
    omega
  · have := hl.degree
    have := hr.degree
    omega
  exact Or.inr ⟨hl,hr⟩

end BoxMoments.Periods.Triangle.Record
