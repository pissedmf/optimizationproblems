module

public import BoxMoments.Separate.Reading

/-!
# Recombination over the primes

The ordered pair of shares is independent of p. The same two
leading coefficients therefore pay for every prime power at once.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Separate

open Pairing Pairing.Local

variable {q p H K a b D A : ℕ} {c d d' : ZMod q}

/-- The extra factor on the volume term in §10.7. -/
def extra (c d : ZMod q) :=
  ∏ p ∈ q.primeFactors, p ^ penalty (ord p q) (ord p (depth c)) (ord p (depth d))

theorem extra_pos (c d : ZMod q) : 0 < extra c d :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem extra_le (c d : ZMod q) (hp : p ∈ q.primeFactors) :
    penalty (ord p q) (ord p (depth c)) (ord p (depth d)) ≤ ord p (extra c d) :=
  ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (extra_pos c d).ne').mp
    (dvd_prod_of_mem _ hp)

theorem through_five (c d : ZMod q) (h : ∀ p ∈ q.primeFactors,
    ord p (depth c) + ord p (depth d) = 0 → ord p q ≤ 5) : extra c d = 1 := by
  unfold extra
  refine prod_eq_one fun p hp => ?_
  unfold penalty
  split
  next he => rw [shallow (h p hp he),pow_zero]
  rw [pow_zero]

theorem shared_cost (p : ℕ) (ha : 0 < a) (hb : 0 < b) (hg : Nat.gcd a b ∣ 2) :
    min (ord p a) (ord p b) ≤ ord p 2 := by
  have h := ord_le p hg (by decide)
  rwa [ord,Nat.factorization_gcd ha.ne' hb.ne',Finsupp.inf_apply] at h

theorem dvd_of_levels {X : ℕ} (hq : q ≠ 0) (hx : 0 < X)
    (h : ∀ p ∈ q.primeFactors, ord p q ≤ ord p X) : q ∣ X := by
  rw [← Nat.factorization_le_iff_dvd hq hx.ne',Finsupp.le_def]
  intro p
  by_cases hp : p ∈ q.primeFactors
  · exact h p hp
  rw [show q.factorization p = 0 from
    not_not.mp (fun he => hp (Finsupp.mem_support_iff.mpr he))]
  exact Nat.zero_le _

variable [NeZero q]

theorem compare (R : Record c d H K a D A) (S : Record c d' H K b D A)
    (hf : Full c d) (hg : Full c d') (hd : depth d' = depth d)
    (h : Nat.gcd a b ∣ 2) (hθ : S.θ ≤ R.θ) :
    q ∣ R.W.u.natAbs * S.W.v.natAbs * extra c d * 2 := by
  have hu := Int.natAbs_pos.mpr R.W.nonzero.1
  have hv := Int.natAbs_pos.mpr S.W.nonzero.2
  have hl := extra_pos c d
  refine dvd_of_levels (NeZero.ne q) (by positivity) fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hq := Nat.dvd_of_mem_primeFactors hp
  have hs := (S.charges hg hpr hq).2
  rw [hd] at hs
  have hv' := combine S.range.1 hθ R.range.2 (coefficient_budget hf hpr hq)
    (R.charges hf hpr hq).1 hs
  have he := shared_cost p (R.level ▸ depth_pos _) (S.level ▸ depth_pos _) h
  rw [ord_mul p (by positivity) (by decide),ord_mul p (by positivity) hl,ord_mul p hu hv]
  exact hv'.trans (Nat.add_le_add (Nat.add_le_add_left (extra_le _ _ hp) _) he)

theorem volume (R : Record c d H K a D A) (S : Record c (-d) H K b D A)
    (hf : Full c d) (h : Nat.gcd a b ∣ 2) :
    q ≤ A^2 * (H*K) * extra c d * 2 := by
  have h' (d₁ d₂ : ZMod q) (i j : ℕ) (U : Record c d₁ H K i D A) (V : Record c d₂ H K j D A)
      (hd : q ∣ U.W.u.natAbs * V.W.v.natAbs * extra c d₁ * 2) :
      q ≤ A^2 * (H*K) * extra c d₁ * 2 := by
    have hu := Int.natAbs_pos.mpr U.W.nonzero.1
    have hv := Int.natAbs_pos.mpr V.W.nonzero.2
    have he := extra_pos c d₁
    rw [sq,mul_mul_mul_comm A A H K]
    exact (Nat.le_of_dvd (by positivity) hd).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul U.W.sizes.1 V.W.sizes.2)))
  rcases le_total S.θ R.θ with hl|hl
  · exact h' _ _ _ _ R S (compare R S hf hf.neg (depth_neg d) h hl)
  have ht := h' _ _ _ _ S R (compare S R hf.neg hf (depth_neg d).symm (by rwa [Nat.gcd_comm]) hl)
  simpa only [extra,depth_neg] using ht

end BoxMoments.Separate
