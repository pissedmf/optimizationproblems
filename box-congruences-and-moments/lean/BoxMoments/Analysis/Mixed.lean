module

public import BoxMoments.Analysis.Energy

/-!
# Mixed sums, conjugation and signed fibres

All dependent choices of signs in this file are fixed before the tuple
or the target is selected. No condition on the number of repetitions
of a residue class is needed.
-/

@[expose] public section

noncomputable section

open Finset ComplexConjugate

namespace BoxMoments

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]

/-- Cartesian product of the finite input lists. -/
def box (s : ι → Finset α) : Finset (ι → α) := Fintype.piFinset s

@[simp] theorem mem_box {s : ι → Finset α} {x : ι → α} :
    x ∈ box s ↔ ∀ i, x i ∈ s i := Fintype.mem_piFinset

theorem card_box (s : ι → Finset α) : (box s).card = ∏ i, (s i).card := by
  simp [box, Fintype.card_piFinset]

/-- Total phase for an input tuple. -/
def total (z : ι → α → ZMod q) (x : ι → α) : ZMod q := ∑ i, z i (x i)

/-- Tensor product weight on a tuple. -/
def tensor (w : ι → α → ℂ) (x : ι → α) : ℂ := ∏ i, w i (x i)

/-- The product of the squared counting norms of the individual weights. -/
def weightMass (s : ι → Finset α) (w : ι → α → ℂ) : ℝ := ∏ i, mass (s i) (w i)

/-- The normalized mixed moment of section 1. -/
def mixed (s : ι → Finset α) (z : ι → α → ZMod q) (w : ι → α → ℂ) : ℝ :=
  meanSq (fun u => ∏ i, wave (s i) (z i) (w i) u)

omit [DecidableEq ι] in
theorem mixed_eq (s : ι → Finset α) (z : ι → α → ZMod q) (w : ι → α → ℂ) :
    mixed s z w = (∑ u, ∏ i, ‖wave (s i) (z i) (w i) u‖ ^ 2) / (q : ℝ) := by
  simp only [mixed, meanSq, norm_prod, prod_pow]

omit [Fintype ι] [DecidableEq ι] in
theorem char_additive (s : Finset ι) (f : ι → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem product_wave (s : ι → Finset α) (z : ι → α → ZMod q)
    (w : ι → α → ℂ) (u : ZMod q) :
    (∏ i, wave (s i) (z i) (w i) u) = wave (box s) (total z) (tensor w) u := by
  simp only [wave, total, tensor, box, prod_univ_sum, sum_mul, char_additive, prod_mul_distrib]

theorem tensor_mass (s : ι → Finset α) (w : ι → α → ℂ) :
    mass (box s) (tensor w) = weightMass s w := by
  simp only [mass, weightMass, box, tensor, norm_prod, prod_pow, prod_univ_sum]

theorem mixed_profile (s : ι → Finset α) (z : ι → α → ZMod q)
    (w : ι → α → ℂ) :
    mixed s z w = mass univ (profile (box s) (total z) (tensor w)) := by
  unfold mixed
  simp_rw [product_wave]
  exact energy_identity _ _ _

theorem mixed_of_fibres (s : ι → Finset α) (z : ι → α → ZMod q) (w : ι → α → ℂ)
    {B : ℝ} (h : ∀ t, ((fibre (box s) (total z) t).card : ℝ) ≤ B) :
    mixed s z w ≤ B * weightMass s w := by
  rw [mixed_profile, ← tensor_mass]
  exact profile_bound _ _ _ h

/-- A true bit chooses the negative reading. -/
def orient (σ : ι → Bool) (z : ι → α → ZMod q) (i : ι) (x : α) : ZMod q :=
  if σ i then -z i x else z i x

/-- Reversing a list requires conjugating the weight too. -/
def orientWeight (σ : ι → Bool) (w : ι → α → ℂ) (i : ι) (x : α) : ℂ :=
  if σ i then conj (w i x) else w i x

theorem wave_neg (s : Finset α) (z : α → ZMod q) (w : α → ℂ) (u : ZMod q) :
    wave s (fun x => -z x) (fun x => conj (w x)) u = conj (wave s z w u) := by
  simp only [wave, neg_mul, AddChar.map_neg_eq_conj, map_sum, map_mul (starRingEnd ℂ)]

omit [DecidableEq ι] in
theorem mixed_orient (s : ι → Finset α) (z : ι → α → ZMod q) (w : ι → α → ℂ)
    (σ : ι → Bool) :
    mixed s (orient σ z) (orientWeight σ w) = mixed s z w := by
  rw [mixed_eq, mixed_eq]
  congr 1
  refine sum_congr rfl fun u _ => prod_congr rfl fun i _ => ?_
  unfold orient orientWeight
  cases h : σ i <;> simp [wave_neg]

omit [DecidableEq ι] in
theorem weightMass_orient (s : ι → Finset α) (w : ι → α → ℂ) (σ : ι → Bool) :
    weightMass s (orientWeight σ w) = weightMass s w := by
  refine prod_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  cases h : σ i <;> simp [orientWeight, h]

/-- Formula (7.1) in full, for arbitrary choices of signs. -/
theorem signed_identity (s : ι → Finset α) (z : ι → α → ZMod q)
    (w : ι → α → ℂ) (σ : ι → Bool) :
    mixed s z w =
      mass univ (profile (box s) (total (orient σ z)) (tensor (orientWeight σ w))) :=
  (mixed_orient s z w σ).symm.trans (mixed_profile _ _ _)

/-- It suffices to count fibres in one reading, even for complex weights. -/
theorem mixed_of_signed_fibres (s : ι → Finset α) (z : ι → α → ZMod q)
    (w : ι → α → ℂ) (σ : ι → Bool) {B : ℝ}
    (h : ∀ t, ((fibre (box s) (total (orient σ z)) t).card : ℝ) ≤ B) :
    mixed s z w ≤ B * weightMass s w := by
  rw [← mixed_orient s z w σ, ← weightMass_orient s w σ]
  exact mixed_of_fibres _ _ _ h

end BoxMoments
