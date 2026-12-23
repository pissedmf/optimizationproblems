module

public import BoxMoments.Local.Alphabet

/-!
# From the leading-ratio estimate to the sharp two-list result

The fixed integer lost in precision absorbs the exceptional primes in
Lemma 10.3, the dyadic digit and the divisors of nonzero differences
of the two reduced exponents.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

open Patch

def loss (C D : ℕ) := C * 2 * D.factorial

variable {D C B m n : ℕ}

theorem loss_pos (D : ℕ) (hC : 0 < C) : 0 < loss C D :=
  Nat.mul_pos (Nat.mul_pos hC (by decide)) (Nat.factorial_pos _)

theorem loss_bound (p D : ℕ) (hC : 0 < C) :
    ord p C + ord p 2 ≤ ord p (loss C D) := by
  rw [loss,ord_mul p (Nat.mul_pos hC (by decide)) (Nat.factorial_pos _),
    ord_mul p hC (by decide)]
  omega

theorem gap_bound (p : ℕ) (hC : 0 < C) (hm : m ≤ D) (hn : n ≤ D) :
    ord p (gap m n) ≤ ord p (loss C D) := by
  rcases eq_or_ne m n with rfl | h
  · simp [gap,ord]
  · exact ord_le p (dvd_mul_of_dvd_right (Nat.dvd_factorial (gap_pos h) (gap_le hm hn)) _)
      (loss_pos D hC)

theorem codes (h : LeadingBound) : LocalCodes := by
  intro D
  obtain ⟨B,C,hB,hC,hl⟩ := h D
  refine ⟨size D B,loss C D,size_pos D hB,loss_pos D hC,?_⟩
  intro q inst c d H K h' A a b E f k P p hmem
  obtain ⟨hp,hpq,_⟩ := Nat.mem_primeFactors.mp hmem
  let g := ord p (precision q a b k.X k.Y (loss C D))
  let r := ord p (h' * gain q k.X k.Y (loss C D))
  change Encoded k (p^g) (p^r) _ E f
  by_cases hact : 0 < g ∨ ord p h' < r
  · have ha := activate (packet_levels p P (loss_pos D hC)) hact
    have hfix := loss_bound p D hC
    let j := ord p h' + ord p q - (ord p k.X + ord p k.Y + ord p C)
    have hj : 0 < j := by unfold j; have := ha.strict; omega
    have hprec : j + (ord p a + ord p k.X) + (ord p a + ord p k.Y) + ord p C ≤
        (ord p a + ord p h') + (ord p a + ord p q) := by
      unfold j
      have := ha.strict
      omega
    have hk := P.good
    obtain ⟨l,hlabel⟩ := hl p k.m k.n _ _ _ _ j hp hk.posm hk.posn hk.bdM hk.bdN hj hprec
    have hg : g ≤ j := by unfold j; have := ha.quotient; omega
    apply active_code P hp hpq ha hg _ (l := l) hlabel hB
    intro hr
    have ht := ha.reaches hr
    have hv := gap_bound p hC hk.powers.2.1 hk.powers.2.2
    refine ⟨hv.trans_lt (ha.loss hr),?_⟩
    change r + ord p 2 ≤ j
    unfold j
    omega
  · push Not at hact
    exact inactive (size_pos D hB) (fun _ hz _ hw => packet_agreement p P hz hw)
      (Nat.eq_zero_of_le_zero hact.1) hact.2

theorem profiles (h : ∀ d, ChartSupply d) (hl : LeadingBound) : Profiles :=
  profiles_of_codes h (codes hl)

theorem moments (h : ∀ d, ChartSupply d) (hl : LeadingBound)
    (hp : Leading.StrictRanges (fun _ : Fin 2 => 1)) : TwoLists :=
  moments_of_codes h (codes hl) hp

end BoxMoments.Pairing.Local
