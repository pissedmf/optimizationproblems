module

public import BoxMoments.Dimension.Linear

/-!
# The number of equations needed to isolate finitely many points

This auxiliary number is used to combine several loci in one application
of the height theorem. No identification with geometric dimension is
needed. The coordinate equations always supply a finite list.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Dimension

variable {k σ J : Type*} [Field k]

structure Tests (V : Set (σ → k)) (a : σ → k) (J : Type*) where
  eqn : J → MvPolynomial σ k
  initial : ∀ j, eval a (eqn j) = 0
  finite : {x ∈ V | ∀ j, eval x (eqn j) = 0}.Finite

namespace Tests

variable {V : Set (σ → k)} {a : σ → k}

def coordinates (a : σ → k) (V : Set (σ → k)) : Tests V a σ where
  eqn j := X j - C (a j)
  initial j := by simp
  finite := by
    apply (Set.finite_singleton a).subset
    rintro x ⟨_,hx⟩
    exact Set.mem_singleton_iff.mpr (funext fun j => by simpa [sub_eq_zero] using hx j)

def reindex (D : Tests V a J) {L : Type*} (e : L ≃ J) : Tests V a L where
  eqn j := D.eqn (e j)
  initial _ := D.initial _
  finite := by
    apply D.finite.subset
    rintro x ⟨hx,h⟩
    exact ⟨hx,e.surjective.forall.mpr h⟩

end Tests

variable [Fintype σ]

theorem exists_tests (V : Set (σ → k)) (a : σ → k) :
    ∃ m, Nonempty (Tests V a (Fin m)) :=
  ⟨Fintype.card σ,⟨(Tests.coordinates a V).reindex (Fintype.equivFin σ).symm⟩⟩

open Classical in
def number (V : Set (σ → k)) (a : σ → k) := Nat.find (exists_tests V a)

theorem minimal (V : Set (σ → k)) (a : σ → k) :
    Nonempty (Tests V a (Fin (number V a))) := by
  classical
  exact Nat.find_spec (exists_tests V a)

theorem Tests.bound [Fintype J] {V : Set (σ → k)} {a : σ → k} (D : Tests V a J) :
    number V a ≤ Fintype.card J := by
  classical
  exact Nat.find_min' (exists_tests V a) ⟨D.reindex (Fintype.equivFin J).symm⟩

open Poles

variable {ι : Type*} [Fintype ι] {n : ι → ℕ}

theorem number_slice {a : Vector n k} {w : ℕ → Vector n k} {m : ℕ} {V : Set (Vector n k)}
    (hs : (slice a w m V).Finite) : number (pack '' V) (pack a) ≤ m * Fintype.card ι := by
  let g (j : Fin m × ι) := linear a (w j.1.val) j.2
  have hg (j) : eval (pack a) (g j) = 0 := (linear_eq ..).mpr rfl
  have hf : {z ∈ pack '' V | ∀ j, eval z (g j) = 0}.Finite := by
    apply (hs.image pack).subset
    rintro _ ⟨⟨x,hx,rfl⟩,he⟩
    refine ⟨x,⟨hx,fun t ht i => ?_⟩,rfl⟩
    exact (linear_eq ..).mp (he (⟨t,ht⟩,i))
  let D : Tests (pack '' V) (pack a) (Fin m × ι) := ⟨g,hg,hf⟩
  simpa using D.bound

end BoxMoments.Dimension
