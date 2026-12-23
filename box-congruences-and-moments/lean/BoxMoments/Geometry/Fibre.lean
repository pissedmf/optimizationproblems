module

public import BoxMoments.Support.Selection

/-!
# A fixed collection of equations for a moving support

Only the finite equations, their primality, the density of rational
points over the field of germs and the existence of a varying coordinate
are exposed to the geometric input. The sizes of the sets of sites
play no role in that input.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.Geometry

open Asymptotic Support

variable {ι : Type*} {S : Scale}

def idealOf (G : Finset (MvPolynomial ι S.source)) :=
  Ideal.span (MvPolynomial.map S.reduce '' (G : Set (MvPolynomial ι S.source)))

def zeros (I : Ideal (MvPolynomial ι S.ground)) :=
  {x : ι → S.ground | ∀ f ∈ I, eval x f = 0}

structure Fibre (S : Scale) (ι : Type*) where
  equations : Finset (MvPolynomial ι S.source)
  prime : (idealOf equations).IsPrime
  varying : ∃ j, ∀ c : S.ground, X j - C c ∉ idealOf equations
  dense : ∀ f : MvPolynomial ι S.ground, (∀ x ∈ zeros (idealOf equations), eval x f = 0) →
    f ∈ idealOf equations

namespace Fibre

def ideal (V : Fibre S ι) := idealOf V.equations

def contains (V : Fibre S ι) (i : ℕ) (x : ι → ℤ) :=
  ∀ f ∈ V.equations, eval x (Support.specialize f i) = 0

variable [Fintype ι] {E T : Sites ι} {h : Bounded S E} {t β : ℝ}

theorem extract (ht : Stable S h.reading T t β) (hb : 0 ≤ β) :
    ∃ V : Fibre S ι, V.ideal = h.reading.relations T ∧
      ∀ᶠ i in U, ∀ x ∈ T i, V.contains i x := by
  obtain ⟨G,hG,he⟩ := Support.equations h ht.subset
  change idealOf G = h.reading.relations T at hG
  refine ⟨⟨G,by rw [hG]; exact ht.prime,by rw [hG]; exact ht.vary hb,?_⟩,hG,he⟩
  rw [hG]
  exact fun f hf x hx => hf _ (in_locus hx)

end Fibre

variable {κ L J : Type*} [Fintype κ]

/-- A principal open on the support and a principal open on the product
with the free coefficient variables. -/
structure Opens (V : Fibre S ι) (J κ : Type*) where
  chart : MvPolynomial ι S.source
  tuple : MvPolynomial (Variables J ι κ) S.source
  chart_ne : MvPolynomial.map S.reduce chart ∉ V.ideal
  tuple_ne : ∃ x c, (∀ j, x j ∈ zeros V.ideal) ∧ atTuple (MvPolynomial.map S.reduce tuple) x c ≠ 0

/-- Hypotheses for lifting an integral point to the chosen geometric
model. They do not include a counting bound or a congruence. -/
structure Admissible {V : Fibre S ι} (O : Opens V J κ) (B : Tests ι κ L)
    (i p : ℕ) (x : J → ι → ℤ) (c : κ → ℤ) : Prop where
  prime : p.Prime
  onFibre : ∀ j, V.contains i (x j)
  distinct : Function.Injective x
  same : ∀ j k, residue p (x j) = residue p (x k)
  chart : ∀ j, ¬p ∣ (eval (x j) (Support.specialize O.chart i)).natAbs
  tests : ∀ j l, ¬p ∣ (B.eval l (x j) c).natAbs
  openSet : atTuple (Support.specialize O.tuple i) x c ≠ 0

end BoxMoments.Geometry
