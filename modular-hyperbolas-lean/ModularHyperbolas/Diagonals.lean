module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Ring

/-!
# Diagonal divisibility in §9

At each marked hyperplane we assume that the restricted differential
has rank at most `N - 2` after quotienting by the conormal line. Its rank
before the quotient is then at most `N - 1`. The order-`N` minors vanish
on the hyperplane and factor directly over the given domain, even when
different offsets have the same reduction. The geometric application
still requires the rank hypothesis and polynomial presentation.
-/

@[expose] public section

noncomputable section

namespace ModularHyperbolas.Diagonals

open MvPolynomial Module

variable {α β : Type*} {N : ℕ}

section Rank
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype β]

/-- A linear map killing at most one dimension can decrease the rank of a
matrix by at most one. For differentials the kernel is the conormal line. -/
theorem rank_before_quotient [Fintype α] (M : Matrix α β K) (π : (α → K) →ₗ[K] V)
    (hπ : finrank K (LinearMap.ker π) ≤ 1)
    (h : finrank K (LinearMap.range (π.comp M.mulVecLin)) + 2 ≤ N) :
    M.rank < N := by
  let W := LinearMap.range M.mulVecLin
  let f := π.domRestrict W
  have hr : LinearMap.range f ≤ LinearMap.range (π.comp M.mulVecLin) := by
    rintro _ ⟨⟨_, y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  have hk : (LinearMap.ker f).map W.subtype ≤ LinearMap.ker π := by
    exact Submodule.map_le_iff_le_comap.mpr fun _ hx => hx
  have h₁ := Submodule.finrank_mono hr
  have h₂ := (Submodule.finrank_mono hk).trans hπ
  rw [Submodule.finrank_map_subtype_eq] at h₂
  have h₃ := f.finrank_range_add_finrank_ker
  rw [← Matrix.finrank_range_mulVecLin]
  change finrank K W < N
  omega

/-- Every order-`N` minor vanishes below rank `N`. -/
theorem minor_zero (M : Matrix α β K) (h : M.rank < N)
    (a : Fin N → α) (b : Fin N → β) : (M.submatrix a b).det = 0 := by
  by_contra hn
  have hh := (M.rank_submatrix_le a b).trans_lt h
  rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hh
  exact lt_irrefl N hh

end Rank

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The coordinate equation `X i - δ` of a marked hyperplane. -/
def factor (p : ι × R) : MvPolynomial ι R := X p.1 - C p.2

/-- Substitution of `δ` for `X i`, preserving all the remaining variables. -/
def restrictTo (p : ι × R) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval (fun i => if i = p.1 then C p.2 else X i)

@[simp]
theorem restrictTo_C (p : ι × R) (r : R) : restrictTo p (C r) = C r := by
  rw [restrictTo, aeval_C, algebraMap_eq]

@[simp]
theorem restrictTo_X (p : ι × R) (i : ι) :
    restrictTo p (X i) = if i = p.1 then C p.2 else X i := aeval_X _ _

/-- Polynomial division along one diagonal by a monic coordinate equation. -/
theorem factor_dvd_sub (p : ι × R) (f : MvPolynomial ι R) :
    factor p ∣ f - restrictTo p f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul, restrictTo_X]
    by_cases h : i = p.1
    · rw [ite_eq_left h, h, show f * X p.1 - restrictTo p f * C p.2 =
          f * factor p + (f - restrictTo p f) * C p.2 by unfold factor; ring]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hf _)
    · rw [ite_eq_right h, ← sub_mul]
      exact dvd_mul_of_dvd_left hf _

theorem factor_dvd_iff (p : ι × R) (f : MvPolynomial ι R) :
    factor p ∣ f ↔ restrictTo p f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp [factor]
  · intro h
    simpa only [h, sub_zero] using factor_dvd_sub p f

variable [IsDomain R]

/-- Distinct hyperplanes stay distinct in the polynomial ring. This only
uses inequality of offsets, never invertibility of their difference. -/
theorem restrictTo_factor_ne_zero {p q : ι × R} (h : p ≠ q) :
    restrictTo p (factor q) ≠ 0 := by
  rw [factor, map_sub, restrictTo_X, restrictTo_C, sub_ne_zero]
  by_cases hq : q.1 = p.1
  · rw [ite_eq_left hq]
    intro he
    exact h (Prod.ext hq.symm ((C_injective ι R) he))
  · rw [ite_eq_right hq]
    intro he
    have h₁ := congrArg (eval (fun _ : ι => (1 : R))) he
    have h₀ := congrArg (eval (fun _ : ι => (0 : R))) he
    simp only [eval_X, eval_C] at h₁ h₀
    exact zero_ne_one (h₀.trans h₁.symm)

/-- The polynomial `Q`. Index by pairs of variables and offsets, so one
variable may carry several fixed offsets and disjoint variables may have
the same offset. -/
def Q (s : Finset (ι × R)) : MvPolynomial ι R := ∏ p ∈ s, factor p

/-- The linear coordinate factors are prime over any integral domain. -/
theorem prime_factor (p : ι × R) : Prime (factor p) := by
  constructor
  · intro h
    have he := congrArg (eval (fun _ : ι => p.2 + 1)) h
    simp [factor] at he
  constructor
  · intro hu
    have he := (factor_dvd_iff p 1).mp (isUnit_iff_dvd_one.mp hu)
    simp at he
  · intro a b
    simp only [factor_dvd_iff, map_mul, mul_eq_zero, imp_self]

/-- Divisibilities at distinct hyperplanes multiply, even for powers. -/
theorem power_product_dvd (s : Finset (ι × R)) (k : ℕ) (f : MvPolynomial ι R)
    (h : ∀ p ∈ s, factor p ^ k ∣ f) : Q s ^ k ∣ f := by
  classical
  unfold Q
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨g, rfl⟩ := h p (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hp, mul_pow]
    apply mul_dvd_mul_left
    apply ih
    intro q hq
    apply (prime_factor q).pow_dvd_of_dvd_mul_left k _ (h q (Finset.mem_insert_of_mem hq))
    intro hd
    have hz := (factor_dvd_iff q _).mp ((prime_factor q).dvd_of_dvd_pow hd)
    exact restrictTo_factor_ne_zero (show q ≠ p from fun hqp => hp (hqp ▸ hq)) hz

/-- Simultaneous vanishing gives divisibility by the full product. -/
theorem product_dvd (s : Finset (ι × R)) (f : MvPolynomial ι R)
    (h : ∀ p ∈ s, restrictTo p f = 0) : Q s ∣ f := by
  simpa only [pow_one] using power_product_dvd s 1 f (by
    intro p hp
    simpa only [pow_one] using (factor_dvd_iff p f).mpr (h p hp))

/-- Evaluate the remaining indeterminates at their generic values.
Keeping the unused variable in the ambient fraction field is harmless
because the inclusion of the restricted polynomial ring is injective. -/
def generic (p : ι × R) :
    MvPolynomial ι R →+* FractionRing (MvPolynomial ι R) :=
  (algebraMap _ _).comp (restrictTo p).toRingHom

/-- From the rank bound on each restricted differential to a common
factor of every order-`N` minor, directly over the coefficient domain. -/
theorem minor_dvd [Fintype β] (s : Finset (ι × R)) (M : Matrix α β (MvPolynomial ι R))
    (h : ∀ p ∈ s, (M.map (generic p)).rank < N) (a : Fin N → α) (b : Fin N → β) :
    Q s ∣ (M.submatrix a b).det := by
  apply product_dvd
  intro p hp
  have he : generic p (M.submatrix a b).det = 0 := by
    rw [RingHom.map_det]
    exact minor_zero _ (h p hp) a b
  exact IsFractionRing.to_map_eq_zero_iff.mp he

local notation "Poly" => MvPolynomial ι R
local notation "Frac" => FractionRing (MvPolynomial ι R)

/-- Local data for a coefficient of a tensor power of a pulled-back top
form. After clearing a denominator nonzero on the hyperplane, the
coefficient is a sum of products of `k` order-`N` minors. All choices,
including the chart and the matrix, may vary with the hyperplane. The
projection models the map to differentials on the hyperplane, with
the differentials of the offsets included in its kernel relation. -/
def LocalPresentation (p : ι × R) (N k : ℕ) (f : Poly) : Prop :=
  ∃ (m n l : ℕ) (M : Matrix (Fin m) (Fin n) Poly)
    (π : (Fin m → Frac) →ₗ[Frac] (Fin m → Frac))
    (d : Poly) (c : Fin l → Poly)
    (a : Fin l → Fin k → Fin N → Fin m) (b : Fin l → Fin k → Fin N → Fin n),
    generic p d ≠ 0 ∧
    finrank Frac (LinearMap.ker π) ≤ 1 ∧
    finrank Frac (LinearMap.range (π.comp (M.map (generic p)).mulVecLin)) + 2 ≤ N ∧
    d * f = ∑ j, c j * ∏ i, (M.submatrix (a j i) (b j i)).det

/-- Divisibility along diagonals, given rank and local minor presentations.
The offsets need only be distinct for a fixed variable. The quotient has
coefficients in the original domain, in particular when it is a valuation
ring. No global choice of a denominator is needed. -/
theorem diagonal_divisibility (s : Finset (ι × R)) (N k : ℕ) (f : Poly)
    (h : ∀ p ∈ s, LocalPresentation p N k f) : Q s ^ k ∣ f := by
  apply power_product_dvd
  intro p hp
  obtain ⟨m, n, l, M, π, d, c, a, b, hd, hπ, hr, he⟩ := h p hp
  have hnd : ¬factor p ∣ d := by
    intro hdiv
    apply hd
    change algebraMap Poly Frac (restrictTo p d) = 0
    rw [(factor_dvd_iff p d).mp hdiv, map_zero]
  apply (prime_factor p).pow_dvd_of_dvd_mul_left k hnd
  rw [he]
  apply Finset.dvd_sum
  intro j _
  apply dvd_mul_of_dvd_right
  have hM := rank_before_quotient _ π hπ hr
  have hm (i : Fin k) : factor p ∣ (M.submatrix (a j i) (b j i)).det := by
    classical
    simpa only [Q, Finset.prod_singleton] using minor_dvd {p} M
      (N := N) (by simpa using hM) (a j i) (b j i)
  simpa using Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun _ : Fin k => factor p)
    (fun i => (M.submatrix (a j i) (b j i)).det) (fun i _ => hm i)

end ModularHyperbolas.Diagonals
