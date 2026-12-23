module

public import BoxMoments.Adelic.Choice

/-!
# Combining all local tests on one fibre

Each local order is tested for every subset. A single global polynomial
is built for each vector of choices and vanishes on the entire original
fibre. Double counting transfers the short estimate with factor 2^|P|.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {α V I κ ι : Type*} [Fintype V]

/-- A finite averaging principle for choices successful at a fraction of the points. -/
theorem by_density [DecidableEq V] [Nonempty V] (E : Finset α) (choices : α → Finset V)
    {T : ℕ} (ht : ∀ x ∈ E, Fintype.card V ≤ T * (choices x).card)
    {B : ℝ} (h : ∀ v : V, ((E.filter fun x => v ∈ choices x).card : ℝ) ≤ B) :
    (E.card : ℝ) ≤ T * B := by
  have hh : ∑ x ∈ E, (choices x).card =
      ∑ v : V, (E.filter fun x => v ∈ choices x).card := by
    simp only [card_filter]
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun x _ => by simp
  have hc : Fintype.card V * E.card ≤ T * ∑ v : V, (E.filter fun x => v ∈ choices x).card := by
    rw [← hh, mul_sum]
    simpa [mul_comm] using sum_le_sum ht
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  have hs := sum_le_card_nsmul univ _ B (fun v _ => h v)
  rw [nsmul_eq_mul, card_univ] at hs
  rw [mul_left_comm _ (T : ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg T))
  exact_mod_cast hc

variable [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- A fixed alphabet with twice as many symbols as subset tests. -/
def alphabet (ι : Type*) [Fintype ι] := 2 * Fintype.card (Finset ι)

omit [DecidableEq ι] in
theorem alphabet_pos : 0 < alphabet ι := Nat.mul_pos (by decide) Fintype.card_pos

/-- Loss from the finitely many small primes in the scalar selection. -/
def smallLoss (ι : Type*) [Fintype ι] : ℝ := ((alphabet ι : ℝ) ^ alphabet ι)

omit [DecidableEq ι] in
theorem smallLoss_ge_one : 1 ≤ smallLoss ι :=
  one_le_pow₀ (Nat.one_le_cast.mpr (alphabet_pos (ι := ι)))

omit [DecidableEq I] in
theorem expense_bound (p : I → ℕ) (hp : Function.Injective p) (R : ℕ) (hr : 0 < R) :
    (∏ i, expense R (p i)) ≤ R^R := by
  have hc : (univ.filter (fun i => p i < R)).card ≤ R := by
    refine le_trans ?_ (card_range R).le
    exact card_le_card_of_injOn p (fun _ h => mem_range.mpr (mem_filter.mp h).2) hp.injOn
  unfold expense
  rw [← prod_filter (fun i => p i < R) (fun _ => R), prod_const]
  exact Nat.pow_le_pow_right hr hc

variable {p a : I → ℕ} {Q : ℕ}

abbrev Vector (κ ι : Type*) [Fintype ι] := κ → Fin (alphabet ι)

/-- Test family at a single prime. -/
def mix (c : κ → Coeff ι (ZMod Q)) (v : Vector κ ι) : Coeff ι (ZMod Q) :=
  ∑ j, fun e => (v j).val • c j e

omit [DecidableEq κ] in
theorem mix_value (d : ι → ℕ) (c : κ → Coeff ι (ZMod Q)) (v : Vector κ ι)
    (J : Finset ι) (x : ι → ℤ) :
    atSite d (mix c v) J x = ∑ j, (v j).val • atSite d (c j) J x := by
  simp only [mix, atSite_sum, atSite_smul]

def accepts (p a : ℕ) (d : ι → ℕ) (c : κ → Coeff ι (ZMod (p^a)))
    (b : Finset ι → ℕ) (x : ι → ℤ) : Finset (Vector κ ι) :=
  univ.filter (fun v => ∀ J : Finset ι, b J ≤
    expense (alphabet ι) p * addOrderOf (atSite d (mix c v) J x))

theorem accepts_half {p a : ℕ} (hp : p.Prime) (d : ι → ℕ)
    (c : κ → Coeff ι (ZMod (p^a))) (b : Finset ι → ℕ) (x : ι → ℤ)
    (h : ∀ J, ∃ j, b J ≤ addOrderOf (atSite d (c j) J x)) :
    Fintype.card (Vector κ ι) ≤ 2 * (accepts p a d c b x).card := by
  have ht := many_combinations hp (alphabet_pos (ι := ι)) le_rfl
    (fun J j => atSite d (c j) J x) b h
  simpa only [accepts, mix_value, linear] using ht

/-- The local polynomial certificates needed on a fixed set of sites. -/
structure Tests (E : Finset (ι → ℤ)) (p a : I → ℕ) (d : ι → ℕ)
    (c : (i : I) → κ → Coeff ι (ZMod (p i ^ a i))) (b : I → Finset ι → ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  distinct : Function.Injective p
  vanish : ∀ x ∈ E, ∀ i j, atSite d (c i j) ∅ x = 0
  witness : ∀ x ∈ E, ∀ i J, ∃ j, b i J ≤ addOrderOf (atSite d (c i j) J x)

/-- The counting engine of §8. The target order for a subset can depend
on that subset and on the prime. The covering polynomial can depend
on the vector of scalar choices, but not on the site being counted. -/
theorem select {E : Finset (ι → ℤ)} {d H : ι → ℕ} {u : ι → ℤ} {L : ι → ℝ}
    {C ε K : ℝ} {c : (i : I) → κ → Coeff ι (ZMod (p i ^ a i))} {b : I → Finset ι → ℕ}
    (t : Tests E p a d c b) (hQ : 1 < Q) (hd : ∀ i, p i ^ a i ∣ Q)
    (hc : 0 ≤ C) (he : E ⊆ sites u H) (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i)
    (hw : ∀ J : Finset ι, J.Nonempty → budget d L J ≤ C * ∏ i, (b i J : ℝ))
    (h : Leading.Tiled d (C * smallLoss ι) ε K) :
    (E.card : ℝ) ≤ (2 : ℝ)^Fintype.card I *
      (K * volume H ^ ε * ∏ i, sides H i / L i) := by
  have : NeZero Q := ⟨by omega⟩
  have : NeZero (alphabet ι) := ⟨alphabet_pos.ne'⟩
  let choices (x : ι → ℤ) := box fun i => accepts (p i) (a i) d (c i) (b i) x
  have ht : ∀ x ∈ E, Fintype.card (I → Vector κ ι) ≤
      2 ^ Fintype.card I * (choices x).card := by
    intro x hx
    have hs := prod_le_prod (s := univ) (fun i _ =>
      accepts_half (t.prime i) d (c i) (b i) x (t.witness x hx i))
    rw [prod_const, card_univ, prod_mul_distrib, prod_const, card_univ] at hs
    rwa [Fintype.card_fun, show (choices x).card = _ from card_box _]
  have hco (i j : I) (hne : i ≠ j) : (p i ^ a i).Coprime (p j ^ a j) :=
    Nat.coprime_pow_primes _ _ (t.prime i) (t.prime j) (t.distinct.ne hne)
  rw [← Nat.cast_ofNat (n := 2) (R := ℝ), ← Nat.cast_pow]
  refine by_density E choices ht fun v => ?_
  let f (i : I) := mix (c i) (v i)
  refine h.bound Q hQ (combine hd f) u H L hl hh _ ((filter_subset _ _).trans he) ?_
  intro x hx
  rcases mem_filter.mp hx with ⟨hx, hv⟩
  constructor
  · rw [atSite_combine]
    refine sum_eq_zero fun i _ => ?_
    unfold f
    simp only [mix_value, t.vanish x hx, smul_zero, sum_const_zero, map_zero]
  intro J hJ
  have hloc (i : I) : b i J ≤ expense (alphabet ι) (p i) * addOrderOf (atSite d (f i) J x) :=
    (mem_filter.mp (mem_box.mp hv i)).2 J
  have ho : (∏ i, b i J) ≤ alphabet ι ^ alphabet ι * addOrderOf (atSite d (combine hd f) J x) := by
    have hs := prod_le_prod (s := univ) (fun i _ => hloc i)
    rw [prod_mul_distrib, ← combine_order hd hco f d J x] at hs
    exact hs.trans (Nat.mul_le_mul_right _ (expense_bound p t.distinct _ alphabet_pos))
  refine (hw J hJ).trans ?_
  rw [mul_assoc, smallLoss]
  apply mul_le_mul_of_nonneg_left _ hc
  exact_mod_cast ho

end BoxMoments.Adelic
