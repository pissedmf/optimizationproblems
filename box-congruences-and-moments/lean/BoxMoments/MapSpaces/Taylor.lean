module

public import BoxMoments.Parameters.Arithmetic
public import BoxMoments.Jets.Curve

/-!
# Taylor expansions from the chosen uniformizers

The approximations of two regular functions may be chosen separately
at every length. Uniqueness of each finite jet gives a single algebra
homomorphism to formal power series on any subalgebra regular at the
mark. Its coefficients detect exactly the conditions imposed there.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace BoxMoments.MapSpaces

open Poles Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P : Place k F} (T : P.Parameter)

def localRing (P : Place k F) : Subalgebra k F where
  carrier := {x | P.atLeast 0 x}
  algebraMap_mem' a := P.atLeast_const a
  zero_mem' := P.atLeast_zero _
  one_mem' := P.atLeast_one
  add_mem' := fun hx hy => atLeast.add hx hy
  mul_mem' := fun hx hy => atLeast.mul_left hx hy

namespace Taylor

def approx (x : localRing P) (H : ℕ) := (T.approximate H x.property).choose

theorem trace (x : localRing P) (H : ℕ) : T.Trace H x (approx T x H) :=
  (T.approximate H x.property).choose_spec

def series (x : localRing P) : PowerSeries k :=
  PowerSeries.mk fun n => (approx T x (n+1)).coeff n

variable {T} {x : localRing P} {p : Polynomial k} {H n : ℕ}

theorem read (h : T.Trace H x p) (hn : n < H) : coeff n (series T x) = p.coeff n := by
  rw [series,coeff_mk]
  have ht := (atLeast.lower h (Nat.succ_le_of_lt hn)).sub (trace T x (n+1))
  rw [sub_sub_sub_cancel_left,← map_sub] at ht
  have he := T.coefficients ht n (Nat.lt_succ_self _)
  rwa [Polynomial.coeff_sub,sub_eq_zero] at he

theorem orders (m : ℕ) :
    P.atLeast m x ↔ ∀ n < m, coeff n (series T x) = 0 := by
  rw [(trace T x m).equiv le_rfl]
  exact forall_congr' fun n => forall_congr' fun hn => by rw [read (trace T x m) hn]

variable (T)

def expand : localRing P →ₐ[k] PowerSeries k where
  toFun := series T
  map_zero' := PowerSeries.ext fun n => by
    rw [read (show T.Trace (n+1) ((0 : localRing P):F) 0 from Parameter.Trace.zero)
      (Nat.lt_succ_self n),Polynomial.coeff_zero,map_zero]
  map_one' := PowerSeries.ext fun n => by
    rw [read (show T.Trace (n+1) ((1 : localRing P):F) 1 from Parameter.Trace.one)
      (Nat.lt_succ_self n),Polynomial.coeff_one,coeff_one]
  map_add' x y := PowerSeries.ext fun n => by
    have h : T.Trace (n+1) ((x+y:localRing P):F) (approx T x (n+1) + approx T y (n+1)) :=
      (trace T x _).add (trace T y _)
    rw [read h (Nat.lt_succ_self n),Polynomial.coeff_add,map_add,
      read (trace T x (n+1)) (Nat.lt_succ_self n),read (trace T y (n+1)) (Nat.lt_succ_self n)]
  map_mul' x y := PowerSeries.ext fun n => by
    have h : T.Trace (n+1) ((x*y:localRing P):F) (approx T x (n+1) * approx T y (n+1)) :=
      (trace T x _).mul (trace T y _)
    rw [read h (Nat.lt_succ_self n),Polynomial.coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_antidiagonal.mp hi
    rw [read (trace T x (n+1)) (by omega : i.1 < n+1),
      read (trace T y (n+1)) (by omega : i.2 < n+1)]
  commutes' a := PowerSeries.ext fun n => by
    have h : T.Trace (n+1) ((algebraMap k (localRing P) a):F) (Polynomial.C a) :=
      Parameter.Trace.const a
    rw [read h (Nat.lt_succ_self n),Polynomial.coeff_C,PowerSeries.algebraMap_apply,
      coeff_C,Algebra.algebraMap_self_apply]

theorem criterion (x : localRing P) (m : ℕ) :
    P.atLeast m x ↔ ∀ n < m, coeff n (expand T x) = 0 := orders m

def term : PowerSeries k →ₐ[k] k where
  toRingHom := PowerSeries.constantCoeff
  commutes' a := by
    rw [PowerSeries.algebraMap_apply]
    exact PowerSeries.constantCoeff_C _

def residue : localRing P →ₐ[k] k :=
  term.comp (expand T)

theorem zero_iff (x : localRing P) : residue T x = 0 ↔ P.atLeast 1 x := by
  rw [criterion T x]
  simp only [Nat.lt_one_iff,forall_eq,coeff_zero_eq_constantCoeff]
  rfl

end Taylor

end BoxMoments.MapSpaces
