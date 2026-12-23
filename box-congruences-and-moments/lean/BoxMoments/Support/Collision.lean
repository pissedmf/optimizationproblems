module

public import BoxMoments.Support.Chart

/-!
# Selecting a single good prime

The selected class has the same polynomial relations as the support.
Only a fixed power bound for the chart values is needed.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.Support

open Asymptotic

variable {ι : Type*} [Fintype ι] {E T : Sites ι} {S : Scale} {t β σ : ℝ}

structure Collision (S : Scale) (T : Sites ι) (t σ : ℝ)
    (a : ℕ → (ι → ℤ) → ℕ) (p : ℕ → ℕ) (V : Sites ι) : Prop where
  subset : Within V T
  many : Many S t V
  prime : ∀ᶠ i in U, (p i).Prime
  large : ∀ᶠ i in U, (S.N i : ℝ)^σ < p i
  clean : ∀ᶠ i in U, ∀ z ∈ V i, ¬ p i ∣ a i z
  same : ∀ᶠ i in U, ∀ x ∈ V i, ∀ y ∈ V i, residue (p i) x = residue (p i) y

theorem collide (hm : Many S (t+β) T) (ht : 0 ≤ t) (hs : 0 < σ)
    (hgap : Fintype.card ι * σ < β) {a : ℕ → (ι → ℤ) → ℕ} {b : ℕ}
    (ha : ∀ᶠ i in U, ∀ x ∈ T i, 0 < a i x ∧ a i x ≤ S.N i^b) :
    ∃ p V, Collision S T t σ a p V := by
  obtain ⟨u,hu,hv⟩ := exists_between (show t < t+β - Fintype.card ι * σ by linarith)
  obtain ⟨D,hD⟩ := ceiling_power S hs b
  have hh : ∀ᶠ i in U, ∃ w : ℕ × Finset (ι → ℤ), (w.1).Prime ∧
      (S.N i : ℝ)^σ < w.1 ∧ w.2 ⊆ T i ∧ (S.N i : ℝ)^u ≤ w.2.card ∧
      (∀ z ∈ w.2, ¬ w.1 ∣ a i z) ∧ ∀ x ∈ w.2, ∀ y ∈ w.2, residue w.1 x = residue w.1 y := by
    filter_upwards [ha,ceiling_comparison S hs,capacity S hm hs (ht.trans_lt hu)
      (by linarith) (2 ^ (2 * D + 1))] with i hi hj hk
    obtain ⟨p,hp,hl,_,V,hV,hc,he,hr⟩ := common_class (T i) (a i) (D := D) hj.1
      (fun x hx => ⟨(hi x hx).1,(hi x hx).2.trans (hD i)⟩) hk
    exact ⟨(p,V),hp,(Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hl),hV,
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hc),he,hr⟩
  obtain ⟨w,hw⟩ := select hh
  refine ⟨fun i => (w i).1,fun i => (w i).2,hw.mono fun _ h => h.2.2.1,?_,
    hw.mono fun _ h => h.1,hw.mono fun _ h => h.2.1,hw.mono fun _ h => h.2.2.2.2.1,
    hw.mono fun _ h => h.2.2.2.2.2⟩
  intro C
  filter_upwards [hw,S.compare hu C] with i hi he
  exact he.trans_le hi.2.2.2.1

theorem Stable.collide_on {h : Bounded S E} (ht : Stable S h.reading T t β)
    (hs : 0 < σ) (hgap : Fintype.card ι * σ < β)
    (F : MvPolynomial ι S.source) (hf : MvPolynomial.map S.reduce F ∉ h.reading.relations T) :
    ∃ p V, Collision S T t σ (fun i z => (eval z (specialize F i)).natAbs) p V ∧
      h.reading.relations V = h.reading.relations T := by
  obtain ⟨W,hw,hm,hv⟩ := ht.chart (lt_of_le_of_lt (by positivity) hgap).le F hf
  obtain ⟨b,hb⟩ := evaluation_bound (h.subset (hw.trans ht.subset)) F
  obtain ⟨p,V,hV⟩ := collide hm ht.nonneg hs hgap
    (a := fun i z => (eval z (specialize F i)).natAbs) (b := b)
    ((hv.and hb).mono fun _ hi z hz => ⟨Int.natAbs_pos.mpr (hi.1 z hz),hi.2 z hz⟩)
  have hu := hV.subset.trans hw
  exact ⟨p,V,⟨hu,hV.many,hV.prime,hV.large,hV.clean,hV.same⟩,ht.keep V hu hV.many⟩

end BoxMoments.Support
