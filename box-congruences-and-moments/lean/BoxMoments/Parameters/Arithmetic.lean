module

public import BoxMoments.Parameters.Taylor
public import BoxMoments.Expansion.Clearing

/-!
# Arithmetic of finite Taylor approximations
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Poles.Place.Parameter.Trace

open Expansion Systems

variable {k F J : Type*} [Field k] [Field F] [Algebra k F] {P : Place k F}
  {T : P.Parameter} {H : ℕ} {x y : F} {p q : k[X]}

theorem exact (p : k[X]) : T.Trace H (T.read p) p := by
  rw [Trace,sub_self]
  exact P.atLeast_zero _

theorem zero : T.Trace H 0 0 := by simpa only [map_zero] using exact (T := T) (H := H) 0

theorem one : T.Trace H 1 1 := by simpa only [map_one] using exact (T := T) (H := H) 1

theorem const (a : k) : T.Trace H (algebraMap k F a) (C a) := by
  rw [← T.read_C]
  exact exact _

theorem parameter (a : ℕ) : T.Trace H (T.t^a) (X^a) := by
  rw [← T.read_X,← map_pow]
  exact exact _

theorem add (h : T.Trace H x p) (g : T.Trace H y q) : T.Trace H (x+y) (p+q) := by
  rw [Trace,map_add,add_sub_add_comm]
  exact atLeast.add h g

theorem mul (h : T.Trace H x p) (g : T.Trace H y q) : T.Trace H (x*y) (p*q) := by
  rw [Trace,map_mul,show x*y - T.read p*T.read q =
      (x-T.read p)*y + T.read p*(y-T.read q) by ring]
  exact (atLeast.mul_right h g.regular).add ((T.read_regular p).mul_left g)

theorem pow (h : T.Trace H x p) (n : ℕ) : T.Trace H (x^n) (p^n) := by
  induction n with
  | zero => simpa only [pow_zero] using one (T := T) (H := H)
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum {I : Finset J} {f : J → F} {g : J → k[X]}
    (h : ∀ j ∈ I, T.Trace H (f j) (g j)) :
    T.Trace H (∑ j ∈ I, f j) (∑ j ∈ I, g j) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {I : Finset J} {f : J → F} {g : J → k[X]}
    (h : ∀ j ∈ I, T.Trace H (f j) (g j)) :
    T.Trace H (∏ j ∈ I, f j) (∏ j ∈ I, g j) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact one
  | @insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem substitution {f : J → F} {g : J → k[X]} (h : ∀ j, T.Trace H (f j) (g j))
    (Q : MvPolynomial J ℤ) : T.Trace H (atVars f Q) (atVars g Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [atVars,atVars,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
    simpa only [Int.coe_castRingHom,map_intCast] using exact (T := T) (H := H) (a : k[X])
  | add _ _ ih ij => rw [map_add,map_add]; exact ih.add ij
  | mul_X f j ih =>
    rw [map_mul,map_mul]
    exact ih.mul (by rw [atVars,atVars,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']; exact h j)

theorem cleared {f : J → F} {g : J → k[X]} (h : ∀ j, T.Trace H (f j) (g j))
    (Q : MvPolynomial (Option J) ℤ) (a : ℕ) :
    T.Trace H (withDen (T.t^a) f Q) (withDen (X^a) g Q) := by
  refine substitution ?_ Q
  rintro (_|j)
  · exact parameter a
  exact h j

theorem equation [Fintype J] {Λ : Finset (J → ℕ)} {f : J → F} {g : J → k[X]}
    {c : Entries Λ → F} {e : Entries Λ → k[X]}
    (hc : ∀ l, T.Trace H (c l) (e l)) (hx : ∀ j, T.Trace H (f j) (g j)) (a : ℕ) (j : Λ) :
    T.Trace H (row (T.t^a) c j f) (row (X^a) e j g) := by
  refine sum fun l _ => ((hc (j,l)).mul ?_).mul ((parameter _).pow _)
  exact prod fun i _ => (hx i).pow _

end BoxMoments.Poles.Place.Parameter.Trace
