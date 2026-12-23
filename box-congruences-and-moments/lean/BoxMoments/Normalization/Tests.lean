module

public import BoxMoments.Normalization.Vector
public import BoxMoments.Normalization.Powers

/-!
# The additional linear equations over the parameter line
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Normalization

open Dimension Clustered

variable {k σ : Type} [Field k] {I : Ideal (Ring σ k)} {x : σ → k}
  {F α ι : Type*} [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N}

abbrev Tests (S : Site k F α Λ K N) :=
  Σ p, Fin (Cluster.count K (S.m p)) × ι

def expense (S : Site k F α Λ K N) := Fintype.card ι * ∑ p, Cluster.count K (S.m p)

theorem card_tests (S : Site k F α Λ K N) : Fintype.card (Tests S) = expense S := by
  rw [expense,Fintype.card_sigma,mul_comm,Finset.sum_mul]
  simp only [Fintype.card_prod,Fintype.card_fin]

def test (B : Conditions S) (e : Fin S.s → ℕ) (y : Variables S.n → Ring σ k)
    (j : Tests S) : Polynomial (Ring σ k) :=
  ((B.T j.1).read MvPolynomial.C y j.2.2).eval₂ C (X ^ (e j.1) * C (MvPolynomial.C (B.z j.1 j.2.1)))

theorem test_map (B : Conditions S) (e : Fin S.s → ℕ) (y : Variables S.n → Ring σ k)
    (j : Tests S) {R : Type*} [CommRing R] (φ : Polynomial (Ring σ k) →+* R) :
    φ (test B e y j) = ((B.T j.1).read ((φ.comp C).comp MvPolynomial.C) ((φ.comp C) ∘ y) j.2.2).eval
      (φ X ^ (e j.1) * (φ.comp C) (MvPolynomial.C (B.z j.1 j.2.1))) := by
  rw [test,hom_eval₂,map_mul,map_pow,← (B.T j.1).read_map,eval_map]
  rfl

theorem test_zero (B : Conditions S) (e : Fin S.s → ℕ) (y : Variables S.n → Ring σ k)
    (hy : ∀ v, MvPolynomial.eval x (y v) = 0) (j : Tests S) :
    sectionMap x (test B e y j) = 0 := by
  rw [test_map,sectionMap,mapRingHom_comp_C]
  have hz : (C.comp (MvPolynomial.eval x)) ∘ y = 0 := by
    funext v
    rw [Function.comp_apply,RingHom.comp_apply,hy,map_zero,Pi.zero_apply]
  rw [hz,Table.read]
  simp [Clustered.linear]

def center (x : σ → k) {τ : Type*} (b : τ → Ring σ k) (v : τ) :=
  b v - MvPolynomial.C (MvPolynomial.eval x (b v))

theorem center_zero (x : σ → k) {τ : Type*} (b : τ → Ring σ k) (v : τ) :
    MvPolynomial.eval x (center x b v) = 0 := by simp [center]

theorem center_point (G : Generic I x) (b : Variables S.n → Ring σ k)
    (hb : MvPolynomial.eval x ∘ b = S.initial) :
    (G.constants ∘ S.initial) + (G.a ∘ center x b) = G.a ∘ b := by
  rw [← hb]
  funext v
  simp only [Pi.add_apply,Function.comp_apply,center,map_sub,Generic.constants,
    RingHom.comp_apply,add_sub_cancel]

end BoxMoments.Normalization
