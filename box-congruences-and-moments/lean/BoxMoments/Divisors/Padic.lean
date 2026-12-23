module

public import BoxMoments.Divisors.Approximation

/-!
# The p-adic leading-ratio lemma

For fixed positive degrees, one exceptional integer and one class bound
work for all primes, all depths, and all leading orders. Every class set
is selected before the polynomials or their order bounds.
-/

@[expose] public section

noncomputable section

open BoxMoments.Pairing.Local Polynomial PadicInt Finset

namespace BoxMoments.Divisors

open scoped Classical in
def unitPart {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] :=
  if hx : x ≠ 0 then ↑(unitCoeff hx) else 0

theorem ratio_classes (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ B D : ℕ, 0 < D ∧ ∀ p [Fact p.Prime], ∀ k : ℕ, 0 < k →
      ∃ s : Finset (ZMod (p^k)), s.card ≤ B ∧
      ∀ i j : ℕ, ∀ F G : ℤ_[p][X], F.natDegree = m → G.natDegree = n →
      F.coeff 0 = 1 → G.coeff 0 = 1 →
      (∀ a, 0 < a → (p:ℤ_[p])^i ∣ F.coeff a) →
      (∀ a, 0 < a → (p:ℤ_[p])^i ∣ G.coeff a) →
      (∀ a, 0 < a → (p:ℤ_[p])^j ∣ (F*G).coeff a) →
      k + F.leadingCoeff.valuation + G.leadingCoeff.valuation + ord p D ≤ i+j →
      toZModPow k (unitPart F.leadingCoeff) ^ (n / Nat.gcd n m) *
      (toZModPow k (unitPart G.leadingCoeff) ^ (m / Nat.gcd n m))⁻¹ ∈ s := by
  obtain ⟨B,D,hD,h⟩ := integer_classes hm hn
  refine ⟨B,D,hD,?_⟩
  intro p hp k hk
  obtain ⟨s,hs,hc⟩ := h p k hp.out hk
  refine ⟨s,hs,?_⟩
  intro i j F G hm' hn' hf hg h₁ h₂ h₃ he
  let N := i+j+k+1
  obtain ⟨A,ha,ha₀,ha',hfa⟩ := approximate (N := N) F hf (by unfold N; omega)
  obtain ⟨T,ht,ht₀,ht',hgt⟩ := approximate (N := N) G hg (by unfold N; omega)
  have hu : Regular p 1 := by
    intro hd
    exact hp.out.not_dvd_one (by exact_mod_cast hd)
  have hw : Conditions p m n F.leadingCoeff.valuation G.leadingCoeff.valuation i j A T :=
    ⟨ha'.trans hm',ht'.trans hn',ha₀.symm ▸ hu,ht₀.symm ▸ hu,hfa,hgt,
      ha.high (by unfold N; omega) h₁,ht.high (by unfold N; omega) h₂,
      (ha.mul ht).high (by unfold N; omega) h₃⟩
  have htgt := hc _ _ _ _ A T hw he
  have hfn : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  have hgn : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hg)
  have h₁' : (A.leadingCoeff : ZMod (p^N)) = toZModPow N F.leadingCoeff := by
    unfold leadingCoeff
    rw [ha']
    exact ha.coeff _
  have h₂' : (T.leadingCoeff : ZMod (p^N)) = toZModPow N G.leadingCoeff := by
    unfold leadingCoeff
    rw [ht']
    exact ht.coeff _
  have h₄ := unit_lift hfn h₁' hk (by unfold N; omega)
  have h₅ := unit_lift hgn h₂' hk (by unfold N; omega)
  simp only [quotient,Pairing.Local.leading,ha₀,ht₀,one_pow,mul_one,Int.cast_pow,h₄,h₅] at htgt
  simpa only [unitPart,dite_eq_left hfn,dite_eq_left hgn] using htgt

theorem two_moments (h : ∀ d, Patch.ChartSupply d)
    (hp : Leading.StrictRanges (fun _ : Fin 2 => 1)) : Pairing.TwoLists :=
  Pairing.Local.moments h leading hp

end BoxMoments.Divisors
