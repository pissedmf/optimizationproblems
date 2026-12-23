module

public import BoxMoments.Counting.Leading
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Local polynomial paths

Local equations are represented by arbitrary lifts of their coefficients
to Z/q. Only their images in Z/(p^a) and in the algebraic closure of
the residue field enter the tests. Paths are arbitrary polynomials,
including inseparable substitutions in positive characteristic.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Path

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Window (Λ : Finset (ι → ℕ)) : Prop where
  down : ∀ e ∈ Λ, ∀ f : ι → ℕ, (∀ i, f i ≤ e i) → f ∈ Λ
  axes : ∀ i, Pi.single i 1 ∈ Λ

omit [Fintype ι] in
theorem Window.down_mem {Λ : Finset (ι → ℕ)} (h : Window Λ)
    {e f : ι → ℕ} (he : e ∈ Λ) (hf : ∀ i, f i ≤ e i) : f ∈ Λ := h.down _ he _ hf

theorem rect_window {d : ι → ℕ} (hd : ∀ i, 0 < d i) : Window (Grid.rect d) := by
  constructor
  · intro e he f hf
    exact Grid.mem_rect.mpr fun i => (hf i).trans (Grid.mem_rect.mp he i)
  intro i
  refine Grid.mem_rect.mpr fun j => ?_
  by_cases h : j = i
  · subst j
    simpa using (show 1 ≤ d i from hd i)
  · simp [Pi.single_eq_of_ne h]

def complexity (Λ : Finset (ι → ℕ)) : ℕ :=
  1 + Λ.card * Λ.sup (fun e => ∑ i, e i)

/-- The degree cutoff in Theorem 1.1. -/
def cutoff (Λ : Finset (ι → ℕ)) (ε : ℝ) :=
  ⌈192 * (Fintype.card ι : ℝ)^3 * (complexity Λ : ℝ) / ε⌉₊

abbrev Systems (ι : Type*) (q : ℕ) := ℕ → List (Coeff ι (ZMod q))

variable {p q : ℕ}

/-- Local substitution into the residue field inside its algebraic closure. -/
def reduce [Fact p.Prime] (hp : p ∣ q) : ZMod q →+* AlgebraicClosure (ZMod p) :=
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp (ZMod.castHom hp (ZMod p))

def Solves (Λ : Finset (ι → ℕ)) (F : Systems ι q) (x : ι → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q → ∀ c ∈ F p,
    Grid.value Λ c (ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)))
      (fun i => (x i : ZMod (p ^ q.factorization p))) = 0

def RigidAt (Λ : Finset (ι → ℕ)) (F : Systems ι q) (K : ℕ) (x : ι → ℤ)
    [Fact p.Prime] (hp : p ∣ q) : Prop :=
  ∀ u : ι → Polynomial (AlgebraicClosure (ZMod p)),
    (∀ i, (u i).natDegree ≤ K) → (∀ i, (u i).eval 0 = (x i : AlgebraicClosure (ZMod p))) →
    (∀ c ∈ F p, Grid.value Λ c (C.comp (reduce hp)) u = 0) → ∀ i, (u i).natDegree = 0

def Good (Λ : Finset (ι → ℕ)) (F : Systems ι q) (K : ℕ) (x : ι → ℤ) : Prop :=
  Solves Λ F x ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p ∣ q), RigidAt Λ F K x hp

section Products

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficients of a product of separate factors minus a constant. -/
def productEq (P : ι → Polynomial R) (c : R) : Coeff ι R :=
  fun e => Grid.separate P e - c * Grid.separate (fun _ : ι => (1 : Polynomial R)) e

theorem productEq_value (d : ι → ℕ) (P : ι → Polynomial R) (c : R)
    (h : ∀ i, (P i).natDegree ≤ d i) (f : R →+* S) (x : ι → S) :
    Grid.value (Grid.rect d) (productEq P c) f x = (∏ i, (P i).eval₂ f (x i)) - f c := by
  have h1 (i : ι) : (1 : Polynomial R).natDegree ≤ d i := by simp
  calc
    _ = Grid.value (Grid.rect d) (Grid.separate P) f x - f c *
        Grid.value (Grid.rect d) (Grid.separate (fun _ => (1 : Polynomial R))) f x := by
      simp only [Grid.value, productEq, map_sub, map_mul, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
    _ = _ := by
      rw [Grid.value_separate d P h, Grid.value_separate d _ h1]
      simp

omit [DecidableEq ι] in
/-- There is no nonconstant polynomial path on the nonzero product locus.
No separability of the factors or of the paths is required. -/
theorem product_rigid [IsDomain S] (P : ι → Polynomial R) (c : R)
    (hp : ∀ i, (P i).Monic) (hd : ∀ i, 0 < (P i).natDegree) (hc : IsUnit c)
    (f : R →+* S) (u : ι → Polynomial S)
    (h : (∏ i, (P i).eval₂ (C.comp f) (u i)) = C (f c)) :
    ∀ i, (u i).natDegree = 0 := by
  have hu : IsUnit (∏ i, (P i).eval₂ (C.comp f) (u i)) := by rw [h]; exact (hc.map f).map C
  intro i
  have hunit := isUnit_of_dvd_unit (dvd_prod_of_mem
    (fun j => (P j).eval₂ (C.comp f) (u j)) (mem_univ i)) hu
  have he : ((P i).map f).comp (u i) = (P i).eval₂ (C.comp f) (u i) :=
    Polynomial.eval₂_map _ _ _
  rw [← he] at hunit
  have hz := natDegree_eq_zero_of_isUnit hunit
  rw [natDegree_comp, (hp i).natDegree_map] at hz
  exact (Nat.mul_eq_zero.mp hz).resolve_left (hd i).ne'

/-- Monic product solutions are good for the path test at every cutoff. -/
theorem product_good (d : ι → ℕ) (P : ι → Polynomial (ZMod q)) (c : ZMod q) (K : ℕ)
    (hd : ∀ i, 0 < d i) (hp : ∀ i, (P i).Monic) (he : ∀ i, (P i).natDegree = d i)
    (hc : IsUnit c) (x : ι → ℤ) (hx : (∏ i, (P i).eval (x i : ZMod q)) = c) :
    Good (Grid.rect d) (fun _ => [productEq P c]) K x := by
  have h (i : ι) := (he i).le
  constructor
  · intro p _ _ g hg
    obtain rfl := List.mem_singleton.mp hg
    let f := ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p))
    rw [productEq_value d P c h, sub_eq_zero]
    change (∏ i, (P i).eval₂ f (x i)) = f c
    rw [← hx, map_prod]
    refine prod_congr rfl fun i _ => ?_
    simpa only [map_intCast] using (Polynomial.eval₂_at_apply (p := P i) f (x i : ZMod q))
  · intro p inst hpd u _ _ hf
    have hh := hf (productEq P c) (List.mem_singleton_self _)
    rw [productEq_value d P c h, sub_eq_zero] at hh
    exact product_rigid P c hp (fun i => by rw [he i]; exact hd i) hc (reduce hpd) u hh

end Products

end BoxMoments.Path
