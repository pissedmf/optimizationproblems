module

public import BoxMoments.Obstruction.Counting

/-!
# Polynomial translations of an affine bilinear form

Divisibility in the universal integer polynomial ring is equivalent
to three integer congruences. The equivalence works for composite moduli.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods Patch MvPolynomial

structure Law where
  A : ℤ
  B : ℤ
  C : ℤ

namespace Law

variable (F : Law) {R : Type*} [CommRing R]

def eval (x y : R) := (F.A:R)*x + (F.B:R)*y + (F.C:R)*x*y

def translate (u v : ℤ) : Form :=
  F.eval (X 0 + (u:Form)) (X 1 + (v:Form)) - F.eval (X 0) (X 1)

def Period (m : ℕ) (u v : ℤ) := (m:Form) ∣ F.translate u v

theorem translate_eval (u v : ℤ) (x y : R) :
    substitute x y (F.translate u v) =
      F.eval (x + (u:R)) (y + (v:R)) - F.eval x y := by
  simp only [translate,eval,map_sub,map_mul,map_add,map_intCast,substitute_first,substitute_second]

theorem difference (u v : ℤ) (x y : R) :
    F.eval (x+(u:R)) (y+(v:R)) - F.eval x y =
      ((F.A*u + F.B*v:ℤ):R) + ((F.C*u:ℤ):R)*(y+(v:R)) + ((F.C*v:ℤ):R)*x := by
  simp only [eval,Int.cast_add,Int.cast_mul]
  ring

variable {F} {m : ℕ} {u v : ℤ}

theorem Period.at_values (h : F.Period m u v) (x y : ℤ) :
    (m:ℤ) ∣ F.A*u + F.B*v + F.C*u*(y+v) + F.C*v*x := by
  have ht := map_dvd (substitute x y)
    (show (m:Form) ∣ F.translate u v from h)
  rw [map_natCast,translate_eval,difference] at ht
  simpa only [Int.cast_id] using ht

theorem period_iff :
    F.Period m u v ↔ (m:ℤ) ∣ F.C*u ∧ (m:ℤ) ∣ F.C*v ∧ (m:ℤ) ∣ F.A*u + F.B*v := by
  constructor
  · intro h
    have he := h.at_values 0 (-v)
    have hl := h.at_values 0 (1-v)
    have hr := h.at_values 1 (-v)
    simp only [neg_add_cancel,sub_add_cancel,mul_zero,mul_one,add_zero] at he hl hr
    exact ⟨(dvd_add_right he).mp hl,(dvd_add_right he).mp hr,he⟩
  rintro ⟨hl,hr,he⟩
  rw [Period,translate,difference]
  have cast {d : ℤ} (hd : (m:ℤ) ∣ d) : (m:Form) ∣ (d:Form) := by
    simpa only [Int.cast_natCast] using Int.cast_dvd_cast (α := Form) _ _ hd
  exact dvd_add (dvd_add (cast he) (dvd_mul_of_dvd_left (cast hl) _))
    (dvd_mul_of_dvd_left (cast hr) _)

end Law

end BoxMoments.Obstruction
