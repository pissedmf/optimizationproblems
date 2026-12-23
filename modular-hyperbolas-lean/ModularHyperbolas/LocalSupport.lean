module

public import ModularHyperbolas.Support
public import ModularHyperbolas.ChineseRemainder

/-!
# Uniform support for local equations on translated boxes

This combines the reduction to one polynomial with the argument of §3.
Both the congruence and the gradient are transferred by translating the
polynomial before imposing the height estimate. The rational equation is
then translated back to the original integer sites.
-/

@[expose] public section

namespace ModularHyperbolas.Support

open MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- Substitute `X i + a i` for the variable `X i`. -/
noncomputable def shift (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval (fun i => X i + C (a i))

theorem eval_shift (a x : σ → R) (P : MvPolynomial σ R) :
    eval x (shift a P) = eval (x + a) P := by
  rw [shift, eval_aeval]
  simp [Pi.add_def]

theorem totalDegree_shift_le [Nontrivial R] (a : σ → R) (P : MvPolynomial σ R) :
    (shift a P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_aeval_le
  intro i
  refine (totalDegree_add _ _).trans ?_
  rw [totalDegree_X, totalDegree_C]
  decide

theorem pderiv_shift (a : σ → R) (i : σ) (P : MvPolynomial σ R) :
    pderiv i (shift a P) = shift a (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add P Q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X P j h =>
    rw [map_mul, pderiv_mul, h, pderiv_mul, map_add, map_mul, map_mul]
    by_cases hji : j = i
    · subst j
      simp [shift]
    · simp [shift, hji]

theorem shift_ne_zero [IsDomain R] [Infinite R]
    (a : σ → R) {P : MvPolynomial σ R} (hp : P ≠ 0) : shift a P ≠ 0 := by
  intro hz
  apply hp
  apply MvPolynomial.funext
  intro x
  have h := eval_shift a (x - a) P
  rwa [hz, sub_add_cancel, map_zero, eq_comm, ← map_zero (eval x)] at h

variable {n D q : ℕ}

/-- The integral test is stable under a change of origin. -/
theorem mem_smoothSites_shift {H : Fin n → ℕ} {a x : Fin n → ℤ}
    {P : MvPolynomial (Fin n) ℤ} (hbox : x ∈ box a H)
    (hzero : (eval x P : ZMod q) = 0)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ q → ∃ i, (eval x (pderiv i P) : ZMod p) ≠ 0) :
    x - a ∈ smoothSites q H (shift a P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [Pi.zero_apply, zero_add, Pi.sub_apply]
    have := hbox i
    omega
  · rwa [eval_shift, sub_add_cancel]
  · intro p hp hdiv
    obtain ⟨i, hi⟩ := hsmooth p hp hdiv
    exact ⟨i, by rwa [pderiv_shift, eval_shift, sub_add_cancel]⟩

/-- A degree bound in the untranslated box gives the same bound after translation. -/
theorem transfer_equation {a : Fin n → ℤ} {S : Set (Fin n → ℤ)}
    {T : Set (Fin n → ℤ)} {b : ℕ}
    (hmem : ∀ x ∈ S, x - a ∈ T) (heq : HasEquation b T) :
    HasEquation b S := by
  obtain ⟨f, hf, hfd, hfz⟩ := heq
  let u : Fin n → ℚ := fun i => -(a i : ℚ)
  refine ⟨shift u f, shift_ne_zero _ hf, (totalDegree_shift_le _ _).trans hfd, ?_⟩
  intro x hx
  rw [eval_shift]
  simpa [Pi.add_def, u, sub_eq_add_neg] using hfz _ (hmem x hx)

/-- A degree bound uniform in all the strict-range data from Section 1. -/
def UniformSupport (d : Fin n → ℕ) (γ : ℝ) : Prop :=
  ∃ b : ℕ, ∀ q : ℕ, 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) →
    ∀ (F : ℕ → MvPolynomial (Fin n) ℤ) (S : Finset (Fin n → ℤ)),
      (↑S : Set _) ⊆ box a H → (∀ x ∈ S, LocalConditions q d F x) →
      (weightedVolume d H : ℝ) ≤ (q : ℝ) ^ (1 - γ) → HasEquation b (↑S : Set (Fin n → ℤ))


/-- The application of §3 in §7. The degree bound depends on `n`, `d` and
`γ` through the fixed cost input. -/
theorem uniformSupport_of_cost (hn : 0 < n) {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1 / 2) (hcost : RepetitionCost n (∑ i, d i) γ) :
    UniformSupport d γ := by
  obtain ⟨b, hb⟩ := support_of_cost hn hg hg' hcost
  refine ⟨b, ?_⟩
  intro q hq a H hH F S hs hlocal hvol
  obtain ⟨P, ht, _, _, hP⟩ := crt_sites hq d F S hlocal
  have hM : (volume H : ℝ) ≤ (q : ℝ) ^ (1 - γ) := by
    apply le_trans _ hvol
    apply Nat.cast_le.mpr
    apply Finset.prod_le_prod (s := Finset.univ)
    intro i _
    simpa only [pow_one] using Nat.pow_le_pow_right (hH i) (show 1 ≤ d i from hd i)
  refine transfer_equation (a := a) ?_
    (hb q hq H hH hM (shift a P) ((totalDegree_shift_le _ _).trans ht))
  intro x hx
  exact mem_smoothSites_shift (hs hx) (hP x hx).1 (hP x hx).2

end ModularHyperbolas.Support
