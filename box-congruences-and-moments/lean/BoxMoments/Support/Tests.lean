module

public import BoxMoments.Support.Lifts

/-!
# Tests on a tuple of integral sites

The coefficient variables occur linearly. Each test has a coefficient
one. The result applies to the evaluations of a full polynomial system
and also to the entire list of partial leading coefficients.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.Support

open Asymptotic

variable {ι κ L J : Type*} {S : Scale}

structure Tests (ι κ L : Type*) where
  b : L → κ → MvPolynomial ι ℤ
  unit : ∀ l, ∃ j, b l j = 1

variable [Fintype κ]

def Tests.eval (B : Tests ι κ L) (l : L) (x : ι → ℤ) (c : κ → ℤ) :=
  ∑ j, MvPolynomial.eval x (B.b l j) * c j

namespace Tests

def atRow (B : Tests ι κ L) (l : L) (x : ι → S.source) (j : κ) : S.source :=
  eval₂Hom (Int.castRingHom S.source) x (B.b l j)

theorem specialize_row (B : Tests ι κ L) (l : L) (x : ι → S.source)
    (c : κ → S.source) (i : ℕ) :
    S.read i (form (B.atRow l x) c) = B.eval l (S.read i ∘ x) (S.read i ∘ c) := by
  rw [form,eval,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,atRow,map_eval₂Hom,show (S.read i).comp (Int.castRingHom S.source) =
    RingHom.id ℤ by ext; simp]
  rfl

omit [Fintype κ] in
theorem reduced {p : ℕ → ℕ} (hp : Places p) (B : Tests ι κ L) (l : L)
    (x : ι → S.source) : ∃ j, UnitAt p (B.atRow l x j) := by
  obtain ⟨j,hj⟩ := B.unit l
  refine ⟨j,?_⟩
  rw [atRow,hj,map_one]
  simpa using hp.constant (S := S) one_ne_zero

omit [Fintype κ] in
theorem assemble_comp {R T : Type*} (x : J → ι → R) (c : κ → R) (f : R → T) :
    f ∘ assemble x c = assemble (fun j => f ∘ x j) (f ∘ c) := by
  funext j
  cases j <;> rfl

theorem simultaneous [Fintype L] [Fintype J] {p : ℕ → ℕ} (hp : Places p)
    {q : S.source} (hq : UnitAt p q) (B : Tests ι κ L) (x : J → ι → S.source)
    (a : κ → S.source) (P : MvPolynomial (Variables J ι κ) S.source)
    {c : κ → S.ground} (hc : atTuple (MvPolynomial.map S.reduce P)
      (fun j => S.reduce ∘ x j) c ≠ 0) :
    ∃ k : κ → ℕ, ∀ᶠ i in U,
      atTuple (specialize P i) (fun j => S.read i ∘ x j) (S.read i ∘ lift a q k) ≠ 0 ∧
      ∀ j l, ¬p i ∣ (B.eval l (S.read i ∘ x j) (S.read i ∘ lift a q k)).natAbs := by
  obtain ⟨F,hF⟩ := section_affine (MvPolynomial.map S.reduce P) (fun j => S.reduce ∘ x j)
  have hn : F ≠ 0 := fun he => hc (by rw [← hF,he,map_zero])
  obtain ⟨k,hk,hm⟩ := forms hp hq a (fun y : J × L => B.atRow y.2 (x y.1))
    (fun y => B.reduced hp _ _) F hn
  have he : S.reduce (MvPolynomial.eval (assemble x (lift a q k)) P) ≠ 0 := by
    rw [map_eval]
    rw [hF] at hk
    rw [assemble_comp]
    exact hk
  refine ⟨k,?_⟩
  filter_upwards [Scale.reduce_ne.mp he,eventually_all.mpr
    (fun y => unit_iff.mp (hm y))] with i hi hj
  refine ⟨?_,fun j l => ?_⟩
  · rw [map_eval] at hi
    rw [assemble_comp] at hi
    exact hi
  · have hh := hj (j,l)
    rw [specialize_row] at hh
    exact hh

end Tests

end BoxMoments.Support
