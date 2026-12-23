module

public import ModularHyperbolas.StrictBox
public import ModularHyperbolas.LocalSupport

/-!
# Centering the strict-range data

Translating each equation along with its sites puts all integer coordinates
between one and the corresponding side length. The degree bounds hold over
the full prime-power rings. The polynomial-curve condition is transported
by addition of constants over the algebraic closure.
-/

@[expose] public section

namespace ModularHyperbolas

open MvPolynomial Support

variable {n q : ℕ} {d : Fin n → ℕ} {γ : ℝ}

namespace Support

variable {σ R T : Type*} [CommRing R] [CommRing T]

/-- A translation in each coordinate does not raise any partial degree. -/
theorem degreeOf_shift_le [Nontrivial R] (a : σ → R) (P : MvPolynomial σ R) (i : σ) :
    (shift a P).degreeOf i ≤ P.degreeOf i := by
  classical
  conv_lhs => rw [shift, P.as_sum, map_sum]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le i _ _).trans ?_)
  calc
    _ ≤ ∑ j ∈ m.support, m j * (if i = j then 1 else 0) := by
      apply Finset.sum_le_sum
      intro j _
      refine (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)
      refine (degreeOf_add_le _ _ _).trans ?_
      simp [degreeOf_X]
    _ ≤ m i := by simp [mul_ite]; split <;> simp
    _ ≤ P.degreeOf i := monomial_le_degreeOf i hm

/-- Reducing coefficients commutes with translation. -/
theorem map_shift (φ : R →+* T) (a : σ → R) (P : MvPolynomial σ R) :
    MvPolynomial.map φ (shift a P) = shift (φ ∘ a) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add P Q hp hq => simp only [map_add, hp, hq]
  | mul_X P j h =>
    rw [map_mul, map_mul, h, map_mul, map_mul]
    simp [shift]

/-- Evaluating a translated equation is evaluation at translated arguments. -/
theorem eval₂Hom_shift (φ : R →+* T) (a : σ → R) (P : MvPolynomial σ R) (u : σ → T) :
    eval₂Hom φ u (shift a P) = eval₂Hom φ (fun i => u i + φ (a i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add P Q hp hq => simp only [map_add, hp, hq]
  | mul_X P j h =>
    rw [map_mul, map_mul, h, map_mul]
    simp [shift]

end Support

/-- A polynomial curve through the translated site gives one through the original
site with the same nonconstant coordinates. -/
theorem NoPolynomialCurve.shift {K : Type*} [Field K]
    {P : MvPolynomial (Fin n) K} {z : Fin n → K} (h : NoPolynomialCurve P z)
    (a : Fin n → K) : NoPolynomialCurve (Support.shift a P) (z - a) := by
  intro u hu hP i
  let φ := Polynomial.C.comp (algebraMap K (AlgebraicClosure K))
  rw [eval₂Hom_shift] at hP
  have hzero (j) : Polynomial.eval 0 (u j + φ (a j)) = algebraMap K (AlgebraicClosure K) (z j) := by
    simp [φ, hu, Pi.sub_apply]
  obtain ⟨c, hc⟩ := h _ hzero hP i
  refine ⟨c - algebraMap K (AlgebraicClosure K) (a i), ?_⟩
  rw [map_sub, eq_sub_iff_add_eq]
  exact hc

/-- All four local requirements survive translating sites by `-a` and
substituting `X + a` in the equations. -/
theorem LocalConditions.shift {x : Fin n → ℤ} {F : ℕ → MvPolynomial (Fin n) ℤ}
    (h : LocalConditions q d F x) (a : Fin n → ℤ) :
    LocalConditions q d (fun p => Support.shift a (F p)) (x - a) := by
  intro p e hp he hpe hmax
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow he.ne' hp.one_lt⟩
  have hsub (m : ℕ) :
      (fun i => ((x - a) i : ZMod m)) =
        (fun i => (x i : ZMod m)) - (Int.castRingHom (ZMod m) ∘ a) := by
    funext i
    simp
  obtain ⟨hdeg, heval, ⟨i, hi⟩, hn⟩ := h p e hp he hpe hmax
  simp only [map_shift, hsub]
  refine ⟨fun j => (degreeOf_shift_le _ _ _).trans (hdeg j), ?_, ⟨i, ?_⟩, hn.shift _⟩
  · rwa [eval_shift, sub_add_cancel]
  · rwa [pderiv_shift, eval_shift, sub_add_cancel]

/-- Move the lower corner to zero without changing the modulus, lengths or
number of sites. This step precedes the height estimates. -/
theorem StrictBox.center (X : StrictBox d γ) :
    ∃ Y : StrictBox d γ, Y.a = 0 ∧ Y.q = X.q ∧ Y.H = X.H ∧ Y.S.card = X.S.card := by
  let T := X.S.image (fun x => x - X.a)
  have hin : (↑T : Set _) ⊆ box 0 X.H := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    intro i
    have := X.inside hx i
    simp only [Pi.zero_apply, zero_add, Pi.sub_apply]
    omega
  have hloc : ∀ y ∈ T, LocalConditions X.q d (fun p => shift X.a (X.F p)) y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (X.local_at x hx).shift X.a
  refine ⟨⟨X.q, X.hq, 0, X.H, X.hH, _, T, hin, hloc, X.cap⟩, rfl, rfl, rfl, ?_⟩
  exact Finset.card_image_of_injective _ (fun x y h => by simpa using congrArg (· + X.a) h)

end ModularHyperbolas
