module

public import BoxMoments.MapSpaces.Sections
public import BoxMoments.MapSpaces.Taylor

/-!
# Finite sampling on the source curve

Choose the samples away from any prescribed finite set. The degree
bound and the residue maps prove finite dimensionality and give a
concrete separating set of evaluations for the later recovery argument.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.MapSpaces

open Poles Curve

variable {k F α : Type*} [Field k] [Field F] [Algebra k F]
    (C : Curve k F α) (D : α →₀ ℕ)

abbrev Uniformizers := ∀ p, (C.place p).Parameter

theorem sample [Infinite α] (s : Finset α) (n : ℕ) :
    ∃ q : Fin n ↪ α, ∀ i, q i ∉ s := by
  obtain ⟨t,ht,hn⟩ := s.finite_toSet.infinite_compl.exists_subset_card_eq n
  subst n
  exact ⟨t.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _),
    fun i => ht (t.equivFin.symm i).property⟩

def atPoint (p : α) (hp : D p = 0) : sections C D →ₗ[k] localRing (C.place p) where
  toFun x := ⟨x.val,regular C D hp x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {C} (T : Uniformizers C)

def evaluate (p : α) (hp : D p = 0) : sections C D →ₗ[k] k :=
  (Taylor.residue (T p)).toLinearMap.comp (atPoint C D p hp)

theorem evaluate_zero (p : α) (hp : D p = 0) (x : sections C D) :
    evaluate D T p hp x = 0 ↔ (C.place p).atLeast 1 x.val :=
  Taylor.zero_iff (T p) _

def sampleMap {n : ℕ} (q : Fin n ↪ α) (h : ∀ i, D (q i) = 0) :
    sections C D →ₗ[k] Fin n → k :=
  LinearMap.pi (fun i => evaluate D T (q i) (h i))

theorem injective {n : ℕ} (q : Fin n ↪ α) (h : ∀ i, D (q i) = 0)
    (hn : degree D < n) : Function.Injective (sampleMap D T q h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  apply detects q hn x.property
  intro i
  exact (evaluate_zero D T (q i) (h i) x).mp (congrFun hx i)

include T in
theorem finite [Infinite α] : FiniteDimensional k (sections C D) := by
  obtain ⟨q,h⟩ := sample D.support (degree D+1)
  have hz : ∀ i, D (q i) = 0 := fun i => Finsupp.notMem_support_iff.mp (h i)
  exact FiniteDimensional.of_injective _ (injective D T q hz (Nat.lt_succ_self _))

end BoxMoments.MapSpaces
