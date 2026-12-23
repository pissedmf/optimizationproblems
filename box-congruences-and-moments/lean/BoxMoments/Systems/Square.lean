module

public import BoxMoments.Systems.Combine
public import BoxMoments.Support.Tests

/-!
# One universal test for a square system

The free parameters are the entries of the coefficient matrix. The
tests at a site are the rows evaluated on the monomial vector.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Systems

open Support

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}

abbrev Entries (Λ : Finset (ι → ℕ)) := Λ × Λ

def tests (Λ : Finset (ι → ℕ)) (hz : (0 : ι → ℕ) ∈ Λ) : Tests ι (Entries Λ) Λ where
  b j k := if k.1 = j then monomials Λ MvPolynomial.X k.2 else 0
  unit := by
    intro j
    exact ⟨(j,⟨0,hz⟩),by simp [monomials]⟩

def evaluate {R : Type*} [CommRing R] (Λ : Finset (ι → ℕ)) (c : Entries Λ → ℤ)
    (j : Λ) (x : ι → R) : R :=
  linear (monomials Λ x) (fun e => c (j,e))

theorem evaluates (hz : (0 : ι → ℕ) ∈ Λ) (c : Entries Λ → ℤ)
    (j : Λ) (x : ι → ℤ) :
    (tests Λ hz).eval j x c = evaluate Λ c j x := by
  rw [Tests.eval,Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ _)]
  · unfold evaluate
    simp only [tests,ite_true,monomials,map_prod,map_pow,MvPolynomial.eval_X,linear,
      LinearMap.coe_mk,AddHom.coe_mk]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · intro k _ hk
    simp [tests,hk]

theorem eval_congr {R : Type*} [CommRing R] {c c' : Entries Λ → ℤ}
    (j : Λ) (x : ι → R) (h : ∀ u, (c u : R) = c' u) :
    evaluate Λ c j x = evaluate Λ c' j x := by
  simp only [evaluate,linear,LinearMap.coe_mk,AddHom.coe_mk,h]

variable {q K : ℕ}

def Rigid (Λ : Finset (ι → ℕ)) (q K : ℕ) (c : Entries Λ → ℤ) (x : ι → ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ∣ q → ∀ u : ι → Polynomial (AlgebraicClosure (ZMod p)),
    (∀ i, (u i).natDegree ≤ K) → (∀ i, (u i).eval 0 = (x i : AlgebraicClosure (ZMod p))) →
    (∀ j, evaluate Λ c j u = 0) → ∀ i, (u i).natDegree = 0

/-- A single matrix of residue classes works for all sites and all
integer lifts of its coefficients. -/
theorem compress [NeZero q] (Λ : Finset (ι → ℕ)) (F : Path.Systems ι q) (K : ℕ) :
    ∃ v : Entries Λ → ZMod q, ∀ (c : Entries Λ → ℤ), (∀ j, (c j : ZMod q) = v j) →
      ∀ x, Path.Good Λ F K x →
      (∀ j, evaluate Λ c j (fun i => (x i : ZMod q)) = 0) ∧ Rigid Λ q K c x := by
  obtain ⟨w,hw⟩ := square (allRows Λ F)
  let b (u : Entries Λ) := w u.1 u.2
  refine ⟨fun j => (b j : ZMod q),fun c hc x hx => ⟨?_,?_⟩⟩
  · intro j
    rw [eval_congr (c' := b) j _ hc]
    exact same hw.symm _ (solved hx.1) _ (Set.mem_range_self j)
  · intro p inst hp u hu hz he
    refine rigid hx hp u hu hz (same hw _ ?_)
    rintro _ ⟨j,rfl⟩
    have hh (k : Entries Λ) : (c k : Polynomial (AlgebraicClosure (ZMod p))) = b k := by
      simpa only [map_intCast] using congrArg (C.comp (Path.reduce hp)) (hc k)
    exact (eval_congr (c' := b) j u hh).symm.trans (he j)

end BoxMoments.Systems
