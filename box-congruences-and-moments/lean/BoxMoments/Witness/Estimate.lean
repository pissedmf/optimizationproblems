module

public import BoxMoments.Witness.Uniform

/-!
# The witness estimate of Section 2

If the base point and equation coefficients have pole bound b,
and one witness has order at most b, a normalized polynomial path
cannot solve the equations to order strictly greater than C b.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Witness

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K : ℕ}

def Estimate (Λ : Finset (ι → ℕ)) (K C₀ : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] (D : Orders R) (φ : Base Λ →+* R)
    (a : Path.Slots ι K → R) (b t : ℝ), 0 ≤ b →
    (∀ j, D.high (φ (X j)) (-b)) →
    (∃ B ∈ tests Λ K, ∀ u, b < u → ¬D.high (φ B) u) →
    (∀ i, a (i,0) = point φ i) →
    (∀ j : Index ι K, D.high (a (j.1,j.2.succ)) 0) →
    (∃ (j : Index ι K) (w : R), D.high w 0 ∧ w * a (j.1,j.2.succ) = 1) →
    (∀ j n, D.high ((eqn φ j (Path.paths a)).coeff n) t) → t ≤ C₀*b

theorem estimate (Λ : Finset (ι → ℕ)) (K : ℕ) : ∃ C₀, Estimate Λ K C₀ := by
  obtain ⟨n,hn⟩ := uniform Λ K
  refine ⟨n+1,?_⟩
  rintro R _ D φ a b t hb hφ ⟨B,hB,hβ⟩ h0 ha ⟨s,w,hw,hw'⟩ he
  let ψ := input φ a w
  have hi (j) : ψ (table Λ K j) = a j := congrFun (input_table _ _ _) j
  have iw : ψ (X none) = w := by simp [ψ,input]
  have ic (x) : ψ (C x) = φ x := eval₂Hom_C ..
  have hc : OnChart D ψ b := by
    refine ⟨fun j => by rw [ic]; exact hφ _,?_⟩
    rintro (_|⟨i,j⟩)
    · rw [iw]; exact D.lower hw (by linarith)
    change D.high (ψ (table Λ K (i,j))) _
    rw [hi]
    induction j using Fin.cases with
    | zero => rw [h0]; exact hφ (.inr i)
    | succ k => exact D.lower (ha (i,k)) (by linarith)
  have ht : D.high (φ B) (t - n*b) := by
    rw [← ic]
    refine hn B hB s R D ψ b t hb hc ?_
    rintro (_|i|⟨j,k⟩)
    · rw [equations,map_sub,map_one,map_mul,iw,hi,hw',sub_self]
      exact D.zero _
    · rw [equations,map_sub,hi,h0,point,point,ic,sub_self]
      exact D.zero _
    rw [value,show ψ.comp C = φ from input_comp _ _ _,show ψ ∘ table Λ K = a from
      input_table _ _ _]
    exact he _ _
  by_contra! h
  rw [Nat.cast_add,Nat.cast_one] at h
  exact hβ _ (by linarith) ht

end BoxMoments.Witness
