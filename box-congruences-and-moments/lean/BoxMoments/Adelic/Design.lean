module

public import BoxMoments.Adelic.Rules
public import BoxMoments.Arithmetic.Strata

/-!
# Choosing the relevant prime powers separately for each subset

There is no upper bound on the ambient modulus. A very large factor
is handled by itself. Otherwise the product at the first crossing is
at most the fourth power of the volume. The same volume controls both
the number of codes and the number of primes used in scalar averaging.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {n M : ℕ} {P : Finset ℕ} {E : Finset (Fin n → ℤ)}
  {a D : ℕ → ℕ} {b : ℕ → Fin n → ℕ} {c : (p : ℕ) → Fin n → ZMod (p^a p)}
  {W : ℕ → Finset (Fin n) → ℕ} {L : Fin n → ℝ} {C R η : ℝ}

/-- Information needed before choosing the active prime sets. The function W
gives a guaranteed order, while D accounts for bounded losses at small primes. -/
structure Design (E : Finset (Fin n → ℤ)) (P : Finset ℕ) (a : ℕ → ℕ)
    (c : (p : ℕ) → Fin n → ZMod (p^a p)) (b : ℕ → Fin n → ℕ)
    (D : ℕ → ℕ) (W : ℕ → Finset (Fin n) → ℕ) (M : ℕ) (L : Fin n → ℝ) (C : ℝ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  order : ∀ p ∈ P, ∀ i, addOrderOf (c p i) = p^(b p i)
  unit : ∀ p ∈ P, ∀ x ∈ E, ∀ i, IsUnit (x i : ZMod (p^a p))
  one : ∀ p ∈ P, 1 ≤ D p
  loss : ((∏ p ∈ P, D p : ℕ) : ℝ) ≤ C
  volume : ∀ J, vol L J ≤ M
  capacity : ∀ J, vol L J ≤ C * ((∏ p ∈ P, W p J : ℕ) : ℝ)
  half : ∀ p ∈ P, ∀ J, p^(J.sup (b p)) ≤ (D p * W p J)^2
  zero : ∀ p ∈ P, ∀ J, J.sup (b p) = 0 → W p J = 1
  available : ∀ p ∈ P, ∀ J, ∀ x ∈ E, W p J ≤
    p^precision (b p) (exponent p (part (c p) J x)) J

/-- The active primes, guaranteed orders and code counts for one subset.
Inactive primes have the trivial rule. -/
structure Plan (E : Finset (Fin n → ℤ)) (P : Finset ℕ) (a : ℕ → ℕ)
    (c : (p : ℕ) → Fin n → ZMod (p^a p)) (J : Finset (Fin n)) (L : Fin n → ℝ)
    (C R : ℝ) where
  active : Finset ℕ
  sub : active ⊆ P
  w : ℕ → ℕ
  k : ℕ → ℕ
  rule : ∀ p, Rule E J p (a p) (c p) (w p) (k p)
  outside : ∀ p ∉ active, w p = 1 ∧ k p = 1
  count : ((∏ p ∈ active, k p : ℕ) : ℝ) ≤ R
  primes : (2 : ℝ)^active.card ≤ R
  cover : vol L J ≤ C * ((∏ p ∈ active, w p : ℕ) : ℝ)

namespace Design

theorem one_le (h : Design E P a c b D W M L C) : 1 ≤ C :=
  le_trans (Nat.one_le_cast.mpr (Finset.one_le_prod h.one)) h.loss

theorem plan_of_subset (J : Finset (Fin n)) (S : Finset ℕ) (hs : S ⊆ P)
    (w k : ℕ → ℕ) (t : ∀ p ∈ S, Rule E J p (a p) (c p) (w p) (k p))
    (hk : ∀ p ∈ S, 2 ≤ k p)
    (hcount : ((∏ p ∈ S, k p : ℕ) : ℝ) ≤ R)
    (hcover : vol L J ≤ C * ((∏ p ∈ S, w p : ℕ) : ℝ)) :
    Nonempty (Plan E P a c J L C R) := by
  let f (v : ℕ → ℕ) (p : ℕ) := if p ∈ S then v p else 1
  have he (v : ℕ → ℕ) : (∏ p ∈ S, f v p) = ∏ p ∈ S, v p :=
    prod_congr rfl fun _ hp => ite_eq_left hp
  refine ⟨S, hs, f w, f k, ?_, ?_, by rwa [he], ?_, by rwa [he]⟩
  · intro p
    by_cases hp : p ∈ S
    · simp only [f, ite_eq_left hp]; exact t p hp
    · simp only [f, ite_eq_right hp]; exact trivialRule _ _ _ _ _
  · intro p hp
    simp [f, hp]
  · have h := prod_le_prod (s := S) hk
    rw [prod_const] at h
    exact le_trans (by exact_mod_cast h : (2 : ℝ)^S.card ≤ ((∏ p ∈ S, k p : ℕ) : ℝ)) hcount

theorem huge (h : Design E P a c b D W M L C) (J : Finset (Fin n)) (hR : 2 ≤ R)
    {p : ℕ} (hp : p ∈ P) (hm : M^2 ≤ p^(J.sup (b p))) :
    Nonempty (Plan E P a c J L C R) := by
  let w := p^((J.sup (b p) + 1)/2)
  have hw : M ≤ w := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    unfold w
    rw [← pow_mul]
    exact hm.trans (Nat.pow_le_pow_right (h.prime p hp).pos (by omega))
  refine plan_of_subset J {p} (singleton_subset_iff.mpr hp) (fun _ => w) (fun _ => 2)
    ?_ (fun _ _ => le_rfl) (by simpa using hR) ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact largeRule (h.prime i hp) (h.order i hp) (h.unit i hp) J
  · rw [prod_singleton]
    exact (h.volume J).trans ((Nat.cast_le.mpr hw).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) h.one_le))

theorem ordinary_cover (h : Design E P a c b D W M L C) (J : Finset (Fin n))
    (S : Finset ℕ) (hs : S ⊆ P)
    (hu : M^2 ≤ ∏ p ∈ S, p^(J.sup (b p))) :
    vol L J ≤ C * ((∏ p ∈ S, W p J : ℕ) : ℝ) := by
  have hM : M ≤ (∏ p ∈ P, D p) * ∏ p ∈ S, W p J := by
    have he := hu.trans (prod_le_prod fun p hp => h.half p (hs hp) J)
    rw [prod_pow, prod_mul_distrib] at he
    exact ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp he).trans
      (Nat.mul_le_mul_right _ (prod_le_prod_of_subset_of_one_le hs (fun p hp _ => h.one p hp)))
  refine (h.volume J).trans ((Nat.cast_le.mpr hM).trans ?_)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h.loss (by positivity)

/-- A uniform constant for all the choices of active primes. -/
theorem plan (he : 0 < η) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ {M : ℕ} {E : Finset (Fin n → ℤ)} {P a c b D W L C},
    0 < M → Design E P a c b D W M L C → ∀ J,
    Nonempty (Plan E P a c J L C (R * (M : ℝ)^η)) := by
  obtain ⟨R, hR, hcount⟩ := strata_subpower he
  refine ⟨R, hR, ?_⟩
  intro M E P a c b D W L C hM h J
  by_cases hbig : ∃ p ∈ P, M^2 ≤ p^(J.sup (b p))
  · obtain ⟨p, hp, hm⟩ := hbig
    exact h.huge J (hR.trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow (Nat.one_le_cast.mpr hM) he.le))) hp hm
  let B (p : ℕ) := J.sup (b p)
  let Q := P.filter (fun p => 0 < B p)
  have hQ : Q ⊆ P := filter_subset _ _
  obtain ⟨S, hs, hu, ht⟩ := product_cut Q (fun p => p^B p) (Nat.pow_pos (n := 2) hM)
    (fun p hp => le_of_not_ge (fun h => hbig ⟨p, hQ hp, h⟩))
  have hS : S ⊆ P := hs.trans hQ
  have hpos (p : ℕ) (hp : p ∈ S) := (mem_filter.mp (hs hp)).2
  refine plan_of_subset J S hS (fun p => W p J) (fun p => B p + 1)
    (fun p hp => regularRule (h.prime p (hS hp)) (h.order p (hS hp))
      (h.unit p (hS hp)) (h.available p (hS hp) J))
    (fun p hp => Nat.succ_le_succ (hpos p hp))
    (hcount M S B hM (fun p hp => (h.prime p (hS hp)).two_le) hpos ?_) ?_
  · rw [← pow_mul] at hu
    exact hu
  · rcases ht with heq | ht
    · have hh : (∏ p ∈ S, W p J) = ∏ p ∈ P, W p J := by
        refine prod_subset hS fun p hp hn => h.zero p hp J ?_
        exact Nat.eq_zero_of_not_pos fun ht => hn (heq.symm ▸
          (show p ∈ Q from mem_filter.mpr ⟨hp, ht⟩))
      rw [hh]
      exact h.capacity J
    · exact h.ordinary_cover J S hS ht

end Design

namespace Plan

variable {J : Finset (Fin n)}

theorem extend {S : Finset ℕ} (t : Plan E P a c J L C R) (hs : t.active ⊆ S) :
    (((∏ p ∈ S, t.k p : ℕ) : ℝ) ≤ R) ∧
    vol L J ≤ C * ((∏ p ∈ S, t.w p : ℕ) : ℝ) := by
  rw [← prod_subset (f := t.k) hs (fun p _ hp => (t.outside p hp).2),
    ← prod_subset (f := t.w) hs (fun p _ hp => (t.outside p hp).1)]
  exact ⟨t.count, t.cover⟩

def allPrimes (t : ∀ J, Plan E P a c J L C R) :=
  univ.biUnion (fun J => (t J).active)

theorem subset_all (t : ∀ J, Plan E P a c J L C R) (J : Finset (Fin n)) :
    (t J).active ⊆ allPrimes t :=
  subset_biUnion_of_mem (fun K => (t K).active) (mem_univ J)

theorem all_subset (t : ∀ J, Plan E P a c J L C R) : allPrimes t ⊆ P :=
  biUnion_subset.mpr fun J _ => (t J).sub

theorem all_cost (t : ∀ J, Plan E P a c J L C R) :
    (2 : ℝ)^(allPrimes t).card ≤ R^Fintype.card (Finset (Fin n)) := by
  have ht := prod_le_prod₀ (s := univ) (fun J _ =>
    show (0 : ℝ) ≤ 2^(t J).active.card by positivity) (fun J _ => (t J).primes)
  rw [prod_pow_eq_pow_sum, prod_const, card_univ] at ht
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) card_biUnion_le).trans ht

end Plan

end BoxMoments.Adelic
