module

public import BoxMoments.Poles.Blocks
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear conditions on evaluations with function field coefficients

A contact condition is membership in a linear subspace over the ground
field. We may test it by all linear forms annihilating that subspace,
also when the function field has infinite dimension.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Poles

variable {k F σ : Type*} [Field k] [Field F] [Algebra k F]

def atPoint (t : σ → k) : MvPolynomial σ F →+* F := eval (algebraMap k F ∘ t)

theorem project (P : MvPolynomial σ F) (g : F →ₗ[k] k) :
    ∃ Q : MvPolynomial σ k, ∀ t : σ → k, eval t Q = g (atPoint t P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C (g a),fun t => by simp [atPoint]⟩
  | add P Q hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun t => by rw [map_add,map_add,map_add,hp,hq]⟩
  | mul_X P i hp =>
    obtain ⟨p,hp⟩ := hp
    refine ⟨p*X i,fun t => ?_⟩
    rw [map_mul,map_mul,eval_X,hp,show atPoint t (X i) = algebraMap k F (t i) from eval_X ..,
      mul_comm _ (algebraMap k F _),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

variable {ι : Type*} {n : ι → ℕ} {S : Set (Vector n k)} {y : Slots n → k}

theorem Limit.subspace (h : Limit S y) (P : MvPolynomial (Slots n) F)
    (L : Submodule k F) (hp : ∀ x ∈ S, ∀ s, atPoint (scaled x s) P ∈ L) :
    atPoint y P ∈ L := by
  by_contra hn
  obtain ⟨g,hg,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨Q,hQ⟩ := project P g
  apply hg
  rw [← hQ]
  apply h.relations
  intro x hx s
  rw [hQ,← Submodule.mem_bot k,← he]
  exact ⟨_,hp x hx s,rfl⟩

theorem Limit.homogeneous (h : Limit S y) (i : ι) (b : k)
    (f : Fin (n i) → k) (hl : ∀ x ∈ S, ∑ j, x i j * f j = b) :
    ∑ j, num y i j * f j = den y i * b := by
  let P : MvPolynomial (Slots n) k :=
    (∑ j : Fin (n i), X ⟨i,some j⟩ * C (f j)) - X ⟨i,none⟩ * C b
  have hp (x) (hx : x ∈ S) (s : ι → k) : eval (scaled x s) P = 0 := by
    simp only [P,map_sub,map_sum,map_mul,eval_X,eval_C,scaled,mul_assoc,← Finset.mul_sum,hl x hx,
      sub_self]
  simpa only [num,den,P,map_sub,map_sum,map_mul,eval_X,eval_C,sub_eq_zero] using h.relations P hp

end BoxMoments.Poles
