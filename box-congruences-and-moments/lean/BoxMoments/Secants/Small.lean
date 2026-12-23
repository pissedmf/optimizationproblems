module

public import BoxMoments.Secants.Sizes

/-!
# The exceptional cells for exponents three and four

A digit at p suffices when both exponents are three and p is the
larger prime. If the second exponent is four, use both digits.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Secants

open Pairing

variable {p r q H K : ℕ} {a b : ℤ} {c d : ZMod q} {E : Points}

def Small (p r q : ℕ) := (q = p^3*r^3 ∧ r ≤ p) ∨ q = p^3*r^4

theorem Small.base (h : Small p r q) : p*r ∣ q := by
  rcases h with ⟨h,_⟩ | h <;> rw [h] <;>
    exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))

theorem Small.active (h : Small p r q) : p^3 ∣ q := by
  rcases h with ⟨h,_⟩ | h <;> rw [h] <;> exact dvd_mul_right _ _

theorem Small.linear (h : Small p r q) : q ∣ r*(p*r)^3 := by
  rcases h with ⟨h,_⟩ | h <;> rw [h]
  · exact ⟨r,by ring⟩
  exact dvd_of_eq (by ring)

/-- The area test is insufficient for the same depths at p⁴r⁴. -/
theorem fourth_limit (hp : p.Prime) (hr : r.Prime) :
    ¬ p^4*r^4 ∣ r*(p*r)^3 := by
  have h : 0 < r*(p*r)^3 := by have := hp.pos; have := hr.pos; positivity
  have h' : r*(p*r)^3 < p^4*r^4 := by
    rw [show p^4*r^4 = r*(p*r)^3*p by ring]
    exact lt_mul_of_one_lt_right h hp.one_lt
  exact fun hd => h'.not_ge (Nat.le_of_dvd h hd)

variable [NeZero q]

theorem Panel.four (P : Panel c d a b H K (p*r) r E)
    (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r) (hq : Small p r q) (u : ZMod q) :
    (fibre E (phase c d) u).card ≤ 4 := by
  let F := fibre E (phase c d) u
  have hf : F ⊆ E := filter_subset _ _
  have he : ∀ x ∈ F, phase c d x = u := fun _ hx => (mem_filter.mp hx).2
  have hw := first_test hp hr hn hq.active
  have hcop := separated hp hr hn
  rcases hq with ⟨hq,ho⟩ | hq
  · refine (P.single hw hf he ?_).trans (by decide)
    intro x hx y hy hs
    have hs' := (P.classes _ (hf hx) _ (hf hy)).weaken (dvd_mul_left r p)
    have hpo : (p*p).Coprime r := hcop.mul_left hcop
    exact P.unique (hf hx) (hf hy) ((he x hx).trans (he y hy).symm)
      (small_third (P.area.trans_eq hq) ho) (hs.product hs' hpo)
  · have hv := second_test (p := p) hr (show r^4 ∣ q by rw [hq]; exact dvd_mul_left _ _)
    refine P.double hw hv hf he ?_
    intro x hx y hy hs ht
    have hpo : (p*p).Coprime (r*r) :=
      (hcop.mul_right hcop).mul_left (hcop.mul_right hcop)
    exact P.unique (hf hx) (hf hy) ((he x hx).trans (he y hy).symm)
      (small_fourth (P.area.trans_eq hq) hp.pos) (hs.product ht hpo)

theorem small_estimate (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r) (hq : Small p r q)
    (hc : IsUnit c) (hd : IsUnit d) (hv : H*K ≤ q) (a b : ℤ) :
    EstimateAt (units q a H) (units q b K) c d r p 2 := by
  intro s hs t ht hi hj E he w v
  rw [(separated hp hr hn).symm.lcm_eq_mul,Nat.mul_comm r p] at hi hj
  have P := panel_of_level hc hd hv hq.base hq.linear hs ht hi hj he
  have h : ∀ u, ((fibre E (phase c d) u).card:ℝ) ≤ 4 := fun u => by
    exact_mod_cast P.four hp hr hn hq u
  have hb := pair_count (he.trans (filter_subset _ _)) (by norm_num) h w v
  rwa [show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hb

end BoxMoments.Secants
