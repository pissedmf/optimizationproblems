module

public import BoxMoments.Triples.Deficits

/-!
# When one reading avoids every unbounded loss

On three vertices a forest of double ties without parallel edges is
exactly a collection of at most two distinct two-element subsets.
-/

@[expose] public section

open Finset

namespace BoxMoments.Triples

def relevant (P : Finset ℕ) (b : ℕ → Index → ℕ) := P.filter fun p => 0 < forbidden (b p)

def DoubleForest (P : Finset ℕ) (b : ℕ → Index → ℕ) : Prop :=
  (relevant P b).card ≤ 2 ∧ (∀ p ∈ relevant P b, (tops (b p)).card = 2) ∧
    Set.InjOn (fun p => tops (b p)) (relevant P b)

def Avoidable (P : Finset ℕ) (b : ℕ → Index → ℕ) : Prop :=
  (∑ p ∈ P, forbidden (b p)) < 4 ∨ DoubleForest P b

variable {P : Finset ℕ} {b : ℕ → Index → ℕ} {t : ℕ → Reading → ℕ} {δ : ℕ → ℕ}

theorem forbidden_pair (b : Index → ℕ) : forbidden b ≤ 2 := by
  unfold forbidden
  split_ifs <;> decide

theorem avoid_few (h : ∀ p ∈ P, Separated (b p) (t p) (δ p))
    (hc : ∑ p ∈ P, forbidden (b p) < 4) :
    ∃ r : Reading, ∀ p ∈ P, deficit (b p) (t p r) ≤ δ p := by
  let T := P.biUnion fun p => bad (b p) (t p) (δ p)
  have ht : T.card < 4 :=
    (card_biUnion_le.trans (sum_le_sum fun p hp => bad_count (h p hp))).trans_lt hc
  have hn : T ≠ univ := by
    rintro he
    rw [he,card_univ,Fintype.card_fin] at ht
    omega
  obtain ⟨r,hr⟩ : ∃ r, r ∉ T := by
    by_contra! ha
    exact hn (eq_univ_of_forall ha)
  exact ⟨r,fun p hp => le_of_not_gt fun hx =>
    hr (mem_biUnion.mpr ⟨p,hp,mem_bad.mpr hx⟩)⟩

theorem contained_pair {b : Index → ℕ} {t : Reading → ℕ} {δ : ℕ} {k : Index}
    (h : Separated b t δ) (he : tops b = others k) :
    ∃ r, bad b t δ ⊆ {r,mate k r} := by
  rcases (bad b t δ).eq_empty_or_nonempty with hh|⟨r,hr⟩
  · exact ⟨0,by rw [hh]; exact empty_subset _⟩
  · exact ⟨r,bad_pair h hr he⟩

theorem avoid_forest (h : ∀ p ∈ P, Separated (b p) (t p) (δ p)) (hf : DoubleForest P b) :
    ∃ r : Reading, ∀ p ∈ P, deficit (b p) (t p r) ≤ δ p := by
  let F := relevant P b
  have hsub : F ⊆ P := filter_subset _ _
  suffices hc : ∃ r : Reading, ∀ p ∈ F, deficit (b p) (t p r) ≤ δ p by
    obtain ⟨r,hr⟩ := hc
    refine ⟨r,fun p hp => ?_⟩
    by_contra! hbad
    have hh := card_pos.mpr (show (bad (b p) (t p) (δ p)).Nonempty from ⟨r,mem_bad.mpr hbad⟩)
    exact hbad.not_ge (hr p (mem_filter.mpr ⟨hp,hh.trans_le (bad_count (h p hp))⟩))
  rcases lt_or_eq_of_le hf.1 with hl|he
  · refine avoid_few (fun p hp => h p (hsub hp)) ?_
    have hh : ∑ p ∈ F, forbidden (b p) ≤ ∑ _p ∈ F, 2 := sum_le_sum fun p _ => forbidden_pair _
    rw [sum_const,smul_eq_mul] at hh
    change F.card < 2 at hl
    omega
  obtain ⟨p,q,hne,hpq⟩ := card_eq_two.mp he
  have hp : p ∈ F := by unfold F; rw [hpq]; simp
  have hq : q ∈ F := by unfold F; rw [hpq]; simp
  obtain ⟨i,hi⟩ := tops_pair (hf.2.1 p hp)
  obtain ⟨j,hj⟩ := tops_pair (hf.2.1 q hq)
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hf.2.2 hp hq (hi.trans hj.symm))
  obtain ⟨r,hr⟩ := contained_pair (h p (hsub hp)) hi
  obtain ⟨s,hs⟩ := contained_pair (h q (hsub hq)) hj
  obtain ⟨u,h1,h2,h3,h4⟩ := distinct_pairs i j hij r s
  refine ⟨u,fun v hv => le_of_not_gt fun hh => ?_⟩
  rw [show F = {p,q} from hpq,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · simpa [h1,h2] using hr (mem_bad.mpr hh)
  · simpa [h3,h4] using hs (mem_bad.mpr hh)

theorem avoid (h : ∀ p ∈ P, Separated (b p) (t p) (δ p)) (hf : Avoidable P b) :
    ∃ r : Reading, ∀ p ∈ P, deficit (b p) (t p r) ≤ δ p :=
  hf.elim (avoid_few h) (avoid_forest h)

end BoxMoments.Triples
