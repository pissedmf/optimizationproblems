module

public import BoxMoments.AdicTests.Substitute

/-!
# Simultaneous local tests for an integral patch

At every prime one may add a bounded list of tests with arbitrary
local coefficients and positive real radii. The modulus of each new
congruence can be arbitrarily large compared with the box modulus.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.AdicTests

open Patch

structure Test (p : ℕ) [Fact p.Prime] where
  G : Local p
  B : ℝ
  positive : 0 < B

variable {p : ℕ} [Fact p.Prime]

def Test.rep (t : Test p) := Classical.choice (representative t.G t.positive)

def Test.encode (t : Test p) : Form × ℕ := (t.rep.H,t.rep.e)

abbrev Family := ∀ p : ℕ, [Fact p.Prime] → List (Test p)

variable (L : Family) (A : Problem) {d D C₀ : ℕ} {γ : ℝ}

def tests (q : ℕ) : List (Form × ℕ) :=
  if h : q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    (L q).map Test.encode
  else []

theorem tests_eq : tests L p = (L p).map Test.encode :=
  dite_eq_left (Fact.out : p.Prime)

def extend : Problem := {A with tests := fun q => A.tests q ++ tests L q}

/-- The extra polynomials may be chosen separately at each prime. -/
def Holds (d : ℕ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ A.N → (L p).length ≤ d ∧ ∀ t ∈ L p,
    t.G.totalDegree ≤ d ∧ ∀ z ∈ A.E, ‖value ℚ_[p] z t.G‖ ≤ t.B

theorem valid (ha : A.Valid d γ) (hl : Holds L A d) : (extend L A).Valid (2*d) γ := by
  refine ⟨ha.large,ha.left,ha.right,ha.short,ha.degree.trans (by omega),?_,
    ha.sites,ha.main,ha.regular,?_⟩
  · intro q hq
    let _ : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    obtain ⟨he,ht⟩ := ha.extra q hq
    obtain ⟨he',ht'⟩ := hl q (Nat.dvd_of_mem_primeFactors hq)
    simp only [extend,tests_eq,List.length_append,List.length_map]
    refine ⟨by omega,?_⟩
    intro t h
    rcases List.mem_append.mp h with hm | hm
    · exact (ht _ hm).trans (by omega)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      exact u.rep.degree.trans ((ht' _ hu).1.trans (by omega))
  intro q hq t ht z hz
  let _ : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  simp only [extend,tests_eq] at ht
  rcases List.mem_append.mp ht with hm | hm
  · exact ha.localTests q hq t hm z hz
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    exact (u.rep.point z).mpr (((hl q (Nat.dvd_of_mem_primeFactors hq)).2 _ hu).2 z hz)

def restrict (W : (extend L A).Piece D C₀) : A.Piece D C₀ where
  P := W.P
  Q := W.Q
  T := W.T
  origin := W.origin
  included := W.included
  distinct := W.distinct
  first := W.first
  second := W.second
  main := W.main
  localTests := fun q hq t ht => W.localTests q hq t (List.mem_append_left _ ht)

def Coefficientwise (W : A.Piece D C₀) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ A.N → ∀ t ∈ L p, ∀ i,
    ‖(pull ℚ_[p] W.P W.Q t.G).coeff i‖ ≤ t.B

theorem projected (ha : 1 < A.N) (W : (extend L A).Piece D C₀) :
    Coefficientwise L A (restrict L A W) := by
  intro q hq hdiv t ht
  have hm := Nat.mem_primeFactors.mpr ⟨hq.out,hdiv,by omega⟩
  apply (t.rep.identity W.P W.Q).mp
  apply W.localTests q hm t.encode
  simp only [extend,tests_eq]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ht,rfl⟩)

end BoxMoments.AdicTests
