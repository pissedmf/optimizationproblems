module

public import BoxMoments.Cluster.Obstruction

/-!
# The identity interpolation bound

We record the pole orders of the leading functions at the chosen
evaluation points. A degree count supplies a point where a coefficient
of positive index at most K attains the maximal pole. The formal series
argument excludes that expansion.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace BoxMoments.Cluster

open Witness Systems

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K : ℕ}
  {L : Type} [Field L] [IsAlgClosed L] {D : Gauge L}
  {x u : ι → PowerSeries L} {c : Entries Λ → PowerSeries L} {g : ℝ}

structure Identity (D : Gauge L) (K : ℕ) (c : Entries Λ → PowerSeries L)
    (x u : ι → PowerSeries L) : Prop where
  coeffs : ∀ j, D.series.high (c j) 0
  site : ∀ i, D.series.high (x i) 0
  equations : ∀ j, value c j (x+u) = 0
  trivial : ∀ B, origin c x B ≠ 0 → D.high (origin c x B)⁻¹ 0
  free : ¬Admits (origin c x) K

theorem impossible (h : Identity D K c x u) (hjet : Jet D K u g) : False := by
  obtain ⟨C₀,hc⟩ := estimate Λ K
  have ht : Expansion D c x u 0 1 := by
    refine ⟨le_rfl,?_,?_,?_⟩
    · rw [neg_zero]; exact h.coeffs
    · rw [neg_zero]; exact h.site
    intro j
    rw [h.equations]; exact D.series.zero _
  obtain ⟨B,hB,hn⟩ := criterion.mp h.free
  have hw (r) (hr : (0 : ℝ) < r) : ¬D.high (origin c x B) r := by
    intro hh
    have ha := D.mul (h.trivial B hn) hh
    rw [inv_mul_cancel₀ hn,zero_add] at ha
    exact D.strict r hr ha
  have hh := obstruction hc ht hjet ⟨B,hB,hw⟩
  simp only [mul_zero,sub_zero] at hh
  obtain ⟨j,_⟩ := hjet.attained
  have hk := Nat.zero_lt_of_lt j.2.isLt
  exact (lt_min zero_lt_one (div_pos hjet.positive (Nat.cast_pos.mpr hk))).not_ge hh

/-- An escaped curve after the chosen evaluations. Only the leading
function of a coordinate of maximal pole is needed. -/
structure Escape (ι : Type*) [Fintype ι] (K m H : ℕ) where
  ord : Fin m → ℕ
  positive : ∀ p, 0 < ord p
  budget : ∑ p, ord p ≤ H
  L : Type
  [field : Field L]
  [closed : IsAlgClosed L]
  D : Gauge L
  Λ : Finset (ι → ℕ)
  c : Fin m → Entries Λ → PowerSeries L
  x : Fin m → ι → PowerSeries L
  u : Fin m → ι → PowerSeries L
  g : ℝ
  pole : 0 < g
  vanishes : ∀ p i, coeff 0 (u p i) = 0
  lower : ∀ p i n, D.high (coeff n (u p i)) (-g)
  leading : ∀ p, ∃ i v, D.high v g ∧ v * coeff (ord p) (u p i) = 1
  identities : ∀ p, Identity D K (c p) (x p) (u p)

attribute [instance] Escape.field Escape.closed

theorem Escape.bound {m H : ℕ} (E : Escape ι K m H) : m*K ≤ H := by
  have hu (p) : K < E.ord p := by
    by_contra! h
    obtain ⟨i,v,hv,he⟩ := E.leading p
    have hp := E.positive p
    apply impossible (E.identities p) (g := E.g)
    refine ⟨E.pole,E.vanishes p,E.lower p,⟨i,⟨E.ord p - 1,by omega⟩⟩,v,hv,?_⟩
    change v * coeff (E.ord p - 1 + 1) (E.u p i) = _
    rwa [Nat.sub_add_cancel hp]
  have ht := sum_le_sum (s := univ) (fun p _ => (hu p).le)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using ht.trans E.budget

theorem identities {H : ℕ} {A : ℝ} (hk : 0 < K)
    (move : ∀ m : ℕ, (Fintype.card ι : ℝ)*m < A → Nonempty (Escape ι K m H)) :
    A ≤ (Fintype.card ι : ℝ) * (H/(K : ℝ) + 1) := by
  by_contra! ha
  let m := H / K + 1
  have hm : (m : ℝ) ≤ (H : ℝ)/K + 1 := by
    rw [show m = _ from rfl,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left ((le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr
      (by exact_mod_cast Nat.div_mul_le_self H K)) _
  obtain ⟨E⟩ := move m ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans_lt ha)
  exact (Nat.lt_mul_div_succ H hk).not_ge (by rw [mul_comm]; exact E.bound)

end BoxMoments.Cluster
