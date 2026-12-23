module

public import BoxMoments.Parameters.Order
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# Truncation at a rational point

Choose residues successively, dividing the remainder by the
uniformizer. No completion or choice of a global Taylor map is
needed. A polynomial approximation need not be canonical.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Poles.Place.Parameter

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {P : Place k F}
  (T : P.Parameter) {H n : ℕ} {x : F} {p : k[X]}

def read : k[X] →+* F := eval₂RingHom (algebraMap k F) T.t

theorem read_X : T.read X = T.t := eval₂_X _ _

theorem read_C (a : k) : T.read (C a) = algebraMap k F a := eval₂_C _ _

theorem read_regular (p : k[X]) : P.atLeast 0 (T.read p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,read_X,read_C]
    have hh : P.atLeast n (T.t^n) := P.atLeast_iff.mpr (.inr (T.power _).ge)
    exact (P.atLeast_const a).mul_right hh.regular

theorem coefficients (h : P.atLeast n (T.read p)) :
    ∀ j < n, p.coeff j = 0 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have he : T.t * T.read p.divX + algebraMap k F (p.coeff 0) = T.read p := by
      rw [← read_C,← read_X,← map_mul,← map_add,X_mul_divX_add]
    have h₀ : p.coeff 0 = 0 := by
      have hu := (h.lower (Nat.succ_pos n)).sub (T.high.mul_right (T.read_regular p.divX))
      rw [← he,add_sub_cancel_left] at hu
      exact P.const_zero hu
    rw [h₀,map_zero,add_zero] at he
    have ht : P.atLeast n (T.read p.divX) := by
      apply T.shift (n := 1)
      rw [pow_one,he,add_comm]
      exact h
    rintro (_|j) hj
    · exact h₀
    rw [← coeff_divX]
    exact ih ht j (by omega)

theorem read_order (h : ∀ j < n, p.coeff j = 0) : P.atLeast n (T.read p) := by
  obtain ⟨q,rfl⟩ := X_pow_dvd_iff.mpr h
  rw [map_mul,map_pow,read_X]
  have hh : P.atLeast n (T.t^n) := P.atLeast_iff.mpr (.inr (T.power _).ge)
  exact hh.mul_right (T.read_regular _)

/-- The polynomial and the function agree through degree H-1. -/
def Trace (H : ℕ) (x : F) (p : k[X]) := P.atLeast H (x-T.read p)

theorem approximate (H : ℕ) (hx : P.atLeast 0 x) : ∃ p, T.Trace H x p := by
  induction H generalizing x with
  | zero => exact ⟨0,by rw [Trace,map_zero,sub_zero]; exact hx⟩
  | succ H ih =>
    obtain ⟨a,ha⟩ := T.residue x hx
    let y := (x-algebraMap k F a)/T.t
    have hy : T.t*y = x-algebraMap k F a := mul_div_cancel₀ _ T.nz
    have hy' : P.atLeast 0 y := by
      apply T.shift (n := 1)
      rw [pow_one,hy,add_zero]
      exact ha
    obtain ⟨q,hq⟩ := ih hy'
    rw [Trace] at hq
    have hu := T.high.mul hq
    rw [mul_sub,hy,add_comm] at hu
    exact ⟨C a + X*q,by rw [Trace,map_add,map_mul,read_C,read_X,← sub_sub]; exact hu⟩

variable {T}

theorem Trace.equiv (h : T.Trace H x p) (hn : n ≤ H) :
    P.atLeast n x ↔ ∀ j < n, p.coeff j = 0 := by
  have hh := atLeast.lower h hn
  constructor
  · intro hx
    have ht := hx.sub hh
    rw [sub_sub_cancel] at ht
    exact T.coefficients ht
  intro hc
  have ht := hh.add (T.read_order hc)
  rwa [sub_add_cancel] at ht

theorem Trace.regular (h : T.Trace H x p) : P.atLeast 0 x :=
  (h.equiv (Nat.zero_le _)).mpr (by simp)

end BoxMoments.Poles.Place.Parameter
