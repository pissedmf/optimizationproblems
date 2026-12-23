module

public import BoxMoments.Pairing.Witness

/-!
# Removing the exceptional fibres in one step

A point is retained exactly when some witness exists there. A large
exceptional fibre would itself produce a patch. Its parameter zero would
then certify a point assumed exceptional.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

open Patch

variable {q a b h H K D A : ℕ} {x y : ℤ} {γ ζ : ℝ} {c d : ZMod q}
  {s t : Finset ℤ} {E F : Points}

def Certified (c d : ZMod q) (H K h D A : ℕ) (F : Points) :=
  ∀ e ∈ F, Nonempty (Witness c d H K h D A e)

def Cover (q h : ℕ) (F : Points) (G B : ℝ) :=
  ∃ U : Finset Points, (U.card : ℝ) ≤ B ∧ F ⊆ U.biUnion id ∧
    ∀ Z ∈ U, Z ⊆ F ∧ Advances q h G B Z

def Grouping : Prop :=
  ∀ γ ζ : ℝ, 0 < γ → γ < 1/4 → 0 < ζ → ∀ D A : ℕ,
    ∃ N : ℕ, ∀ (q : ℕ) [NeZero q], N ≤ q →
      ∀ (c d : ZMod q) (H K : ℕ), Tile c d H K γ →
        ∀ x y : ℤ, ∀ a b, Ordered c d a b →
        ∀ h s t E, State (units q x H) (units q y K) c d a b h s t E →
        Certified c d H K h D A E → Cover q h E ((q : ℝ)^(γ/2)) ((q : ℝ)^ζ)

variable [NeZero q]

theorem extract (hb : IntegralSupply 2) (hg : 0 < γ) (hz : 0 < ζ) :
    ∃ D A N : ℕ, ∀ (q : ℕ) [NeZero q], N ≤ q →
      ∀ (c d : ZMod q) (H K : ℕ), Tile c d H K γ →
        ∀ x y : ℤ, ∀ a b h s t E,
        State (units q x H) (units q y K) c d a b h s t E →
        ∃ F ⊆ E, Certified c d H K h D A F ∧
        ∀ u, ((fibre (E \ F) (phase c d) u).card : ℝ) ≤ (q : ℝ)^ζ := by
  classical
  obtain ⟨D,A,N,hN⟩ := hb γ ζ hg hz
  refine ⟨D,A,N,?_⟩
  intro q inst hn c d H K ht x y a b h s t E st
  let F := E.filter (fun e => Nonempty (Witness c d H K h D A e))
  refine ⟨F,filter_subset _ _,fun _ hx => (mem_filter.mp hx).2,fun u => ?_⟩
  by_contra! hbig
  let R := fibre (E \ F) (phase c d) u
  have hq : (1 : ℝ) < q := by exact_mod_cast ht.large
  have hr : R.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((Real.rpow_pos_of_pos (zero_lt_one.trans hq) ζ).trans hbig))
  obtain ⟨e,he⟩ := hr
  have hs : R ⊆ fibre E (phase c d) u := filter_subset_filter _ sdiff_subset
  obtain ⟨W,hw⟩ := hN _ hn (problem_valid ht st hs he) hbig.le
  have hc : 1 < W.T.card :=
    Nat.one_lt_cast.mp ((Real.one_lt_rpow hq (show 0 < ζ/4 by positivity)).trans_le hw)
  obtain ⟨z,hz,hcert⟩ := witnessed ht st hs W hc
  have hz' := mem_sdiff.mp (mem_filter.mp hz).1
  exact hz'.2 (mem_filter.mpr ⟨hz'.1,hcert⟩)

theorem one_round (hp : ChartSupply 2) (h : Grouping) : OneRound := by
  intro γ ζ hg hg' hz
  obtain ⟨D,A,N,hN⟩ := extract (integral_patches hp) hg hz
  obtain ⟨M,hM⟩ := h γ ζ hg hg' hz D A
  refine ⟨max N M,?_⟩
  intro q inst hn c d H K ht x y a b ho r s t E st
  obtain ⟨F,hf,hc,hr⟩ := hN q ((le_max_left _ _).trans hn) _ _ _ _ ht x y _ _ _ _ _ _ st
  have st' : State (units q x H) (units q y K) c d a b r s t F :=
    { st with level := hf.trans st.level }
  obtain ⟨U,hu,hcov,hall⟩ := hM q ((le_max_right _ _).trans hn) _ _ _ _ ht x y _ _ ho _ _ _ _ st' hc
  refine ⟨_,sdiff_subset,hr,U,hu,?_,fun Z hz => ⟨(hall _ hz).1.trans hf,(hall _ hz).2⟩⟩
  intro e he
  by_cases hx : e ∈ F
  · exact mem_union_right _ (hcov hx)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hx⟩)

end BoxMoments.Pairing
