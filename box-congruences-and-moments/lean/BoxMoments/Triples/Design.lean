module

public import BoxMoments.Triples.Amount

/-!
# Profile estimates on an arbitrary subset of a box

The same selection theorem handles the two-prime tests in §10.6,
fixed order data for triples at ordinary moduli
and a uniform half-precision guarantee at large moduli.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {s : Index → Finset ℤ}
  {u : Index → ℤ} {H : Index → ℕ} {E : Finset Point} {ε K C : ℝ}

def size (H : Index → ℕ) (J : Finset Index) := ∏ i ∈ J, H i

theorem size_cast (H : Index → ℕ) (J : Finset Index) :
    (size H J : ℝ) = vol (sides H) J := by simp [size,vol,sides]

theorem size_split (H : Index → ℕ) (k : Index) :
    size H (others k) * H k = size H univ :=
  prod_erase_mul _ _ (mem_univ k)

theorem size_mono (hh : ∀ i, 0 < H i) (J : Finset Index) : size H J ≤ size H univ :=
  Nat.cast_le (α := ℝ) |>.mp (by
    rw [size_cast,size_cast]
    exact vol_mono (sides_ge_one hh) (subset_univ J))

theorem subset_cases (J : Finset Index) :
    J = ∅ ∨ (∃ i, J = {i}) ∨ (∃ k, J = others k) ∨ J = univ := by
  revert J
  decide

def Enough (c : Index → ZMod q) (H : Index → ℕ) (C : ℕ) (f : Shape) :=
  ∀ J, size H J ≤ C * amount c J (f J)

section

variable {n : ℕ} {c : Fin n → ZMod q} {s : Fin n → Finset ℤ}
  {u : Fin n → ℤ} {H : Fin n → ℕ} {E : Finset (Fin n → ℤ)}

def profileMass (E : Finset (Fin n → ℤ)) (c : Fin n → ZMod q) (w : Fin n → ℤ → ℂ) :=
  mass univ (profile E (part c univ) (tensor w))

theorem design_bound (hb : EnergyBound n C ε K) (hC : 1 ≤ C) (hq : 1 < q)
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i)) (hE : E ⊆ box s)
    (f : ℕ → Finset (Fin n) → ℕ)
    (hlo : ∀ p ∈ q.primeFactors, ∀ J, J.sup (levels c p) ≤ f p J * 2)
    (hhi : ∀ p ∈ q.primeFactors, ∀ J, f p J ≤ J.sup (levels c p))
    (hcap : ∀ J, vol (sides H) J ≤ C * ((∏ p ∈ q.primeFactors, p^f p J : ℕ) : ℝ))
    (ht : ∀ p ∈ q.primeFactors, ∀ J, ∀ x ∈ E,
      f p J ≤ budget J (levels c p) (exponent p (part c J x))) (w : Fin n → ℤ → ℂ) :
    profileMass E c w ≤ K * volume H ^ ε * weightMass s w := by
  have hu (x : Fin n → ℤ) (hx : x ∈ E) := on_units hs x (hE hx)
  have h : Design E q.primeFactors q.factorization (localCoeff c) (levels c) (fun _ => 1)
      (fun p J => p^f p J) (∏ i, H i) (sides H) C := by
    refine ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,local_order c,
      fun p _ x hx i => component_unit p (hu x hx i),fun _ _ => le_rfl,by simpa,?_,
      hcap,?_,?_,?_⟩
    · intro J
      rw [volume_cast]
      exact vol_mono (sides_ge_one hh) (subset_univ J)
    · intro p hp J
      rw [one_mul,← pow_mul]
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hlo p hp J)
    · intro p hp J he
      rw [Nat.eq_zero_of_le_zero ((hhi p hp J).trans he.le),pow_zero]
    · intro p hp J x hx
      rw [projected hp (hu x hx)]
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
        ((ht p hp J x hx).trans (budget_precision _ _ _))
  have he : E ⊆ sites u H :=
    fun _ hx => mem_box.mpr fun i => (mem_units.mp (hs i (mem_box.mp (hE hx) i))).1
  have hz := hb h hq (fun p _ => Nat.ordProj_dvd _ p)
    (z := part c univ) (fun x hx p _ => project_part c p univ x (hu x hx)) hh hE he
    (sides_ge_one hh) (fun _ => le_rfl) w
  have hd : ∀ i, sides H i / sides H i = 1 := fun i =>
    div_self (zero_lt_one.trans_le (sides_ge_one hh i)).ne'
  simpa only [profileMass,hd,prod_const_one,mul_one] using hz

end

theorem fixed_bound {D : ℕ} {f : Shape} (hb : EnergyBound 3 D ε K) (hD : 1 ≤ D)
    (hq : 1 < q) (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (hE : E ⊆ box s) (hf : ∀ x ∈ E, orders c x = f) (ht : Enough c H D f)
    (w : Index → ℤ → ℂ) : profileMass E c w ≤ K * volume H ^ ε * weightMass s w := by
  refine design_bound hb (Nat.one_le_cast.mpr hD) hq hh hs hE
    (fun p J => budget J (levels c p) ((f J).factorization p))
    (fun _ _ _ => budget_half _ _ _) (fun _ _ _ => budget_le _ _ _) ?_ ?_ w
  · intro J
    rw [← size_cast,← Nat.cast_mul]
    exact Nat.cast_le.mpr (ht J)
  · intro p hp J x hx
    rw [← hf x hx]
    exact le_rfl

end BoxMoments.Triples
