import BoxMoments.Widths.Four
import BoxMoments.Ratio.Boundary

/-!
# Unit frequencies with constrained widths

These estimates use the two-list theorem and strict leading-coefficient
counts with degree one in each of three and four variables.
-/

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {ε A B : ℝ} {q : ℕ} [NeZero q]

theorem second_range (a b c : Input q) (hp : TwoAt ε A) (h : RepeatAt 2 ε A)
    (ha : 0 ≤ A) (hs : SameSide q (a.length^2) ((b.length*c.length)^2)) :
    three a b c ≤ threeCost a b c ε A := by
  have h₁ := zero_le_one.trans a.length_one
  have h₂ := zero_le_one.trans b.length_one
  have h₃ := zero_le_one.trans c.length_one
  have hf : average (fun u => a.value u ^ 2) ≤ scaleTerm q (a.length^2) (a.square^2) ε A := by
    simpa only [average,sq] using hp q a a
  have hg : average (fun u => (b.value u*c.value u)^2) ≤
      scaleTerm q ((b.length*c.length)^2) ((b.square*c.square)^2) ε A := by
    simpa only [average,pairPower,cost,mul_pow] using h q b c
  have hj := interpolate a.value (fun u => b.value u*c.value u)
    (M := a.length*b.length*c.length) (W := a.square*b.square*c.square)
    hs (by ring) (by ring) (by positivity) (by positivity) (by positivity)
    (mul_nonneg (mul_nonneg a.square_nonneg b.square_nonneg) c.square_nonneg) ha hf hg
  simpa only [three,threeCost,mul_assoc] using hj

theorem RepeatAt.mono {k : ℕ} (h : RepeatAt k ε A) (he : A ≤ B) : RepeatAt k ε B :=
  fun q _ a b => (h q a b).trans (cost_mono _ _ _ _ he)

theorem TwoAt.mono (h : TwoAt ε A) (he : A ≤ B) : TwoAt ε B := by
  intro q inst a b
  exact (h q a b).trans (scale_mono
    (mul_nonneg (zero_le_one.trans a.length_one) (zero_le_one.trans b.length_one))
    (mul_nonneg a.square_nonneg b.square_nonneg) he)

def Special (q : ℕ) (H K L : ℝ) :=
  SameSide q (H^2 * L) (K^2 * L) ∨ SameSide q (H^2) ((K*L)^2)

def Endpoint (ε A : ℝ) := ∀ q [NeZero q], ∀ a b c : Input q,
  Special q a.length b.length c.length → three a b c ≤ threeCost a b c ε A

theorem endpoint (h₃ : Ranges 3) (h₄ : Ranges 4) (hp : Pairing.TwoLists)
    (he : 0 < ε) : ∃ A, 1 ≤ A ∧ Endpoint ε A := by
  obtain ⟨X,hX,hx⟩ := two_at he hp
  obtain ⟨Y,hY,hy⟩ := repeat_one he h₃ hp
  obtain ⟨Z,hZ,hz⟩ := repeat_two he h₃ h₄ hp
  let A := max X (max Y Z)
  have ha : 1 ≤ A := (show 1 ≤ X by linarith).trans (le_max_left _ _)
  refine ⟨A,ha,?_⟩
  intro q inst a b c hs
  rcases hs with h|h
  · exact first_range a b c (hy.mono ((le_max_left _ _).trans (le_max_right _ _)))
      (zero_le_one.trans ha) h
  · exact second_range a b c (hx.mono (le_max_left _ _))
      (hz.mono ((le_max_right _ _).trans (le_max_right _ _))) (zero_le_one.trans ha) h

theorem from_charts (charts : ∀ d, Patch.ChartSupply d) (identity : Pairing.Local.Ratio.Higher)
    (h₂ : Ranges 2) (h₃ : Ranges 3) (h₄ : Ranges 4) (he : 0 < ε) :
    ∃ A, 1 ≤ A ∧ Endpoint ε A :=
  endpoint h₃ h₄ (Pairing.Local.Ratio.two_moments charts identity h₂) he

theorem full_unit (c : ZMod q) (h : addOrderOf c = q) : IsUnit c := by
  rw [conductor,Nat.div_eq_self] at h
  have hc : Nat.Coprime q c.val := h.resolve_left (NeZero.ne _)
  simpa using (ZMod.isUnit_iff_coprime c.val q).mpr hc.symm

theorem Endpoint.permute (h : Endpoint ε A) (f : Fin 3 → Input q)
    (p : Equiv.Perm (Fin 3))
    (hs : Special q (f (p 0)).length (f (p 1)).length (f (p 2)).length) :
    moment f univ ≤ bound f univ ε A := by
  have he {α : Type} [CommMonoid α] (g : Fin 3 → α) :
      ∏ i, g i = g (p 0) * g (p 1) * g (p 2) :=
    (Equiv.prod_comp p g).symm.trans (Fin.prod_univ_three _)
  simp only [moment,bound,widths,squares,he]
  exact h q _ _ _ hs

end BoxMoments.Widths
