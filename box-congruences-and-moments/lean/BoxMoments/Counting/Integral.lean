module

public import BoxMoments.Polynomial.Incidence
public import BoxMoments.Counting.PathEndpoint

/-!
# The integral consequence of the path test

All points of the finite box can use one sufficiently large prime. Its
size can depend on the equations, since the counting constant does not.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Path

variable {ι R : Type*} [Fintype ι] [CommRing R] {Λ : Finset (ι → ℕ)} {K q : ℕ}
  {F : List (Coeff ι ℤ)} {x : ι → ℤ}

def modSystem (q : ℕ) (F : List (Coeff ι ℤ)) : Systems ι q :=
  fun _ => F.map (fun f e => (f e : ZMod q))

theorem mod_value (f : Coeff ι ℤ) (φ : ZMod q →+* R) (y : ι → R) :
    Grid.value Λ (fun e => (f e : ZMod q)) φ y = integralValue Λ f y := by
  simp [Grid.value, integralValue]

theorem mod_solves (h : ∀ f ∈ F, integralValue Λ f x = 0) (q : ℕ) :
    Solves Λ (modSystem q F) x := by
  intro p _ _ g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  rw [mod_value]
  have he := value_map (Λ := Λ) f x (Int.castRingHom (ZMod (p^q.factorization p)))
  rw [h f hf, map_zero] at he
  exact he.symm

/-- Rigid at one point, outside a finite range of primes. -/
theorem good_large (hx : ∀ f ∈ F, integralValue Λ f x = 0)
    (h : Geometric Λ F K x) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → Good Λ (modSystem p F) K x := by
  obtain ⟨B, hb⟩ := specialize_path h
  refine ⟨B, fun p hp hbp => ⟨mod_solves hx p, ?_⟩⟩
  intro l inst hd u hu he hs
  have hl : l = p := (Nat.prime_dvd_prime_iff_eq inst.out hp).mp hd
  subst l
  apply hb p hbp (AlgebraicClosure (ZMod p)) u hu
  refine ⟨he, fun f hf => ?_⟩
  have ht := hs _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
  rwa [mod_value] at ht

theorem good_box {E : Finset (ι → ℤ)} (hx : ∀ x ∈ E, ∀ f ∈ F, integralValue Λ f x = 0)
    (h : ∀ x ∈ E, Geometric Λ F K x) (H : ι → ℕ) :
    ∃ p : ℕ, p.Prime ∧ Fits Λ (sides H) (p : ℝ) ∧
      ∀ x ∈ E, Good Λ (modSystem p F) K x := by
  classical
  choose B hb using fun x : ↥E => good_large (hx x x.property) (h x x.property)
  let T := Λ.sup (fun e => ⌈budget e (sides H) univ⌉₊)
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max T (univ.sup B + 1))
  refine ⟨p, hp, ?_, ?_⟩
  · intro e he
    have he' : ⌈budget e (sides H) univ⌉₊ ≤ T :=
      le_sup (f := fun e => ⌈budget e (sides H) univ⌉₊) he
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (he'.trans ((le_max_left _ _).trans hle)))
  · intro x hx
    let y : ↥E := ⟨x,hx⟩
    have hy : B y ≤ univ.sup B := le_sup (mem_univ y)
    exact hb y p hp (hy.trans_lt ((le_max_right _ _).trans hle))

variable [DecidableEq ι] {a : ι → ℤ} {H : ι → ℕ} {ε A : ℝ}

theorem integral (h : Short Λ K ε A) (hH : ∀ i, 0 < H i) {E : Finset (ι → ℤ)}
    (hs : E ⊆ sites a H) (hx : ∀ x ∈ E, ∀ f ∈ F, integralValue Λ f x = 0)
    (hr : ∀ x ∈ E, Geometric Λ F K x) :
    (E.card : ℝ) ≤ A * volume H ^ ε := by
  obtain ⟨p, hp, hfit, hg⟩ := good_box hx hr H
  exact h.bound p hp.one_lt (modSystem p F) a H hH hfit E hs hg

/-- A strict violation forces a genuine nonconstant geometric path through
one of the selected integer points. -/
theorem path_of_many (h : Short Λ K ε A) (hH : ∀ i, 0 < H i) {E : Finset (ι → ℤ)}
    (hs : E ⊆ sites a H) (hx : ∀ x ∈ E, ∀ f ∈ F, integralValue Λ f x = 0)
    (hm : A * volume H ^ ε < E.card) :
    ∃ x ∈ E, ∃ u : ι → Polynomial (AlgebraicClosure ℚ), (∀ i, (u i).natDegree ≤ K) ∧
      Through Λ F x u ∧ ∃ i, 0 < (u i).natDegree := by
  by_contra! hn
  apply hm.not_ge
  refine integral h hH hs hx fun x he u hu ht i => ?_
  exact Nat.eq_zero_of_le_zero (hn x he u hu ht i)

end BoxMoments.Path
