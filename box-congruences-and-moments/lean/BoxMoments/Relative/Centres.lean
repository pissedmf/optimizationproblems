module

public import BoxMoments.Relative.Ideals
public import BoxMoments.Relative.GeneratorProducts
public import BoxMoments.Relative.Products
public import BoxMoments.Relative.Leading

/-!
# The centres used before blowing up the small diagonal

For partial coefficients, the second ideals add one coefficient at
one site to the original list. For paths they add all the products
of the witness ideal generators. All the ideals are units on the same
principal open, regardless of the exponent of the product.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Relative.Prepared

open Asymptotic Geometry Families LocalHeights Support Systems

variable {ι : Type*} [Fintype ι] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r : ℕ}

section Partial

variable [DecidableEq ι] {d : ι → ℕ} (P : Prepared D r (partials d))

def first : Ideal P.M.R := Ideal.span (Set.range fun j : Fin r => P.equation (j,∅))

def further (a : Blocks ι r) : Ideal P.M.R :=
  P.first ⊔ Ideal.span {P.equation (a.1,a.2.val)}

theorem first_unit (j : Fin r) : P.unitOn P.first :=
  P.unit_of_entry (a := (j,some ∅)) (Ideal.subset_span ⟨j,rfl⟩)

theorem further_unit (a : Blocks ι r) : P.unitOn (P.further a) :=
  P.unit_of_le (P.first_unit a.1) le_sup_left

end Partial

section Clustered

variable {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    (Q : Prepared D r (Systems.tests Λ hz))

def word (K N : ℕ) (w : Paths.Word Λ K r N) :=
  ∏ t, ∏ j, Q.substitute j (w t j).val

def words (K N : ℕ) := Ideal.span (Set.range (Q.word K N))

theorem words_eq (K N : ℕ) : Q.words K N = (∏ j, Q.testsAt K j) ^ N :=
  Paths.powered_span N (fun j (b : ↥(Witness.tests Λ K)) => Q.substitute j b.val)

theorem words_unit (K N : ℕ) : Q.unitOn (Q.words K N) := by
  change (Ideal.mapHom Q.includeRing) (Q.words K N) = ⊤
  have h (j) : (Ideal.mapHom Q.includeRing) (Q.testsAt K j) = 1 :=
    (Q.tests_unit K j).trans Ideal.one_eq_top.symm
  rw [words_eq,map_pow,map_prod]
  simp only [h,prod_const_one,one_pow]
  exact Ideal.one_eq_top

def added (K N : ℕ) : Ideal Q.M.R := Q.common ⊔ Q.words K N

theorem added_unit (K N : ℕ) : Q.unitOn (Q.added K N) :=
  Q.unit_of_le (Q.words_unit K N) le_sup_right

end Clustered

end BoxMoments.Relative.Prepared
