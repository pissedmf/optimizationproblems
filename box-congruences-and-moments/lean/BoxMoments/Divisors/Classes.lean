module

public import BoxMoments.Divisors.Certificate

/-!
# Uniform classes across all leading orders

The absolute value of the constant coefficient bounds the number of
offsets, including at the exceptional primes. The two orderings give
reciprocal sets of unit ratios.
-/

@[expose] public section

noncomputable section

open Polynomial Finset BoxMoments.Pairing.Local BoxMoments.Pairing.Local.Ratio

namespace BoxMoments.Divisors

variable {p k m n d j : ℕ} {z w : ℤ × ℤ}

def quotient (N : ℕ) (z : ℤ × ℤ) := (z.1 : ZMod N) * (z.2 : ZMod N)⁻¹

theorem quotient_eq (hp : p.Prime) (hz : Regular p z.2) (hw : Regular p w.2)
    (h : Same (p^k) z w) : quotient (p^k) z = quotient (p^k) w := by
  apply (hz.cast hp k).mul_left_cancel
  apply (hw.cast hp k).mul_left_cancel
  simp only [quotient]
  have h₁ := ZMod.mul_inv_of_unit _ (hz.cast hp k)
  have h₂ := ZMod.mul_inv_of_unit _ (hw.cast hp k)
  simp only [Same,Int.cast_mul] at h
  rw [mul_left_comm _ _ (_⁻¹),h₁,mul_one]
  calc
    _ = (w.1 : ZMod (p^k)) * z.2 := by rw [mul_comm,h]
    _ = _ := by rw [← mul_assoc,← mul_assoc,mul_comm (w.2 : ZMod (p^k))]
                calc
                  _ = (w.1 : ZMod (p^k))*z.2 * (w.2 * (w.2 : ZMod (p^k))⁻¹) := by rw [h₂,mul_one]
                  _ = _ := by ring

theorem small_image {α β : Type*} {B : ℕ} (t : α → Prop) (f : α → β)
    (l : α → Fin B) (h : ∀ z w, t z → t w → l z = l w → f z = f w) :
    ∃ s : Finset β, s.card ≤ B ∧ ∀ z, t z → f z ∈ s := by
  classical
  let I := univ.filter (fun i : Fin B => ∃ z, t z ∧ l z = i)
  have hi (i : ↥I) : ∃ z, t z ∧ l z = i.val := (mem_filter.mp i.property).2
  choose g hg using hi
  refine ⟨univ.image (fun i : ↥I => f (g i)),card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_coe]
    exact (card_filter_le _ _).trans (by simp)
  intro z hz
  let i : ↥I := ⟨l z,mem_filter.mpr ⟨mem_univ _,z,hz,rfl⟩⟩
  exact mem_image.mpr ⟨i,mem_univ _,h _ _ (hg i).1 hz (hg i).2⟩

def capacity (R : Certificate m n) := (R.P.coeff 0).natAbs * R.width

theorem directed_classes (R : Certificate m n) (hp : p.Prime) (hk : 0 < k) :
    ∃ s : Finset (ZMod (p^k)), s.card ≤ capacity R ∧
      ∀ f g i j : ℕ, ∀ F G : ℤ[X], Conditions p m n f g i j F G →
      k + f + g + ord p R.cost ≤ i+j →
      g * (m / Nat.gcd n m) ≤ f * (n / Nat.gcd n m) →
      quotient (p^k) (Pairing.Local.leading p f g (n / Nat.gcd n m) (m / Nat.gcd n m) F G) ∈ s := by
  let b := n / Nat.gcd n m
  let c := m / Nat.gcd n m
  let j₀ := k + ord p R.Δ + ord p (R.P.coeff 0).natAbs
  let t (d : ℕ) (z : ℤ × ℤ) :=
    Regular p z.2 ∧ (p : ℤ)^j₀ ∣ hom R.P ((p:ℤ)^d*z.1) z.2
  have hclass (d : ℕ) : ∃ s : Finset (ZMod (p^k)), s.card ≤ R.width ∧
      ∀ z, t d z → quotient (p^k) z ∈ s := by
    have ht : 1 ≤ R.width ∧ R.P.natDegree ≤ R.width ∧ R.Δ^2 ≤ R.width := by
      simp [Certificate.width]
    obtain ⟨l,hl⟩ := hom_marks d hp R.bezout R.positive R.constant ht.1 ht.2.1 ht.2.2 hk
      (le_refl j₀)
    exact small_image _ _ l fun z w hz hw he => quotient_eq hp hz.1 hw.1
      (hl z w hz.1 hw.1 hz.2 hw.2 he)
  choose S hs hS using hclass
  let N := (R.P.coeff 0).natAbs
  refine ⟨(range N).biUnion S,card_biUnion_le.trans ?_,?_⟩
  · refine (sum_le_sum (fun d (_ : d ∈ range N) => hs d)).trans ?_
    simp [capacity,N]
  intro f g i j F G h he hg
  rw [R.cost_ord] at he
  have hprec : j₀+f+g+ord p R.L ≤ i+j := by unfold j₀; omega
  have hh := leading_hom hp h R.scale hg hprec (R.bound p f g i j hp F G h hg)
  have hr := leading_regular hp b c h
  have hd := offset_bound (d := f*b-g*c) hp R.constant
    (show ord p (R.P.coeff 0).natAbs < j₀ by unfold j₀; omega) hr
    (root_of_hom hp hr hh (approx_spec hp hr))
  have hn := Nat.factorization_lt p (Int.natAbs_ne_zero.mpr R.constant)
  exact mem_biUnion.mpr ⟨f*b-g*c,mem_range.mpr (hd.trans_lt hn),hS _ _ ⟨hr,hh⟩⟩

theorem reverse_quotient (hp : p.Prime) (hz : Regular p z.1) (hw : Regular p z.2) :
    (quotient (p^k) z.swap)⁻¹ = quotient (p^k) z := by
  apply ZMod.inv_eq_of_mul_eq_one
  simp only [quotient,Prod.fst_swap,Prod.snd_swap]
  calc
    _ = ((z.1:ZMod (p^k))*(z.1:ZMod (p^k))⁻¹) *
        ((z.2:ZMod (p^k))*(z.2:ZMod (p^k))⁻¹) := by ring
    _ = 1 := by rw [ZMod.mul_inv_of_unit _ (hz.cast hp k),
                      ZMod.mul_inv_of_unit _ (hw.cast hp k),one_mul]

theorem integer_classes (hm : 0 < m) (hn : 0 < n) :
    ∃ B D : ℕ, 0 < D ∧ ∀ p k : ℕ, p.Prime → 0 < k →
      ∃ s : Finset (ZMod (p^k)), s.card ≤ B ∧
      ∀ f g i j : ℕ, ∀ F G : ℤ[X], Conditions p m n f g i j F G →
      k + f + g + ord p D ≤ i+j →
      quotient (p^k) (Pairing.Local.leading p f g (n / Nat.gcd n m) (m / Nat.gcd n m) F G) ∈ s := by
  obtain ⟨R⟩ := certificates m n hm hn
  obtain ⟨T⟩ := certificates n m hn hm
  have hd := Nat.mul_pos R.cost_pos T.cost_pos
  refine ⟨capacity R + capacity T,R.cost*T.cost,hd,?_⟩
  intro p k hp hk
  obtain ⟨s,hs,h₁⟩ := directed_classes R hp hk
  obtain ⟨t,ht,h₂⟩ := directed_classes T hp hk
  refine ⟨s ∪ t.image (·⁻¹), (card_union_le _ _).trans
    (Nat.add_le_add hs (card_image_le.trans ht)),?_⟩
  intro f g i j F G h he
  apply mem_union.mpr
  rcases le_total (g * (m / Nat.gcd n m)) (f * (n / Nat.gcd n m)) with hle|hle
  · have hcost := ord_le p (dvd_mul_right R.cost T.cost) hd
    exact Or.inl (h₁ f g i j F G h (by omega) hle)
  · right
    have hcost := ord_le p (dvd_mul_left T.cost R.cost) hd
    rw [Nat.gcd_comm n m] at hle ⊢
    have ha := h₂ g f i j G F (switch h) (by omega) hle
    have hu := leading_regular hp (m / Nat.gcd m n) (n / Nat.gcd m n) (switch h)
    have hv := leading_regular hp (n / Nat.gcd m n) (m / Nat.gcd m n) h
    exact mem_image.mpr ⟨_,ha,reverse_quotient hp hu hv⟩

end BoxMoments.Divisors
