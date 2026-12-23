module

public import BoxMoments.PathGeometry.Rest

/-!
# Exclusion of a retained sequence

Choose the support before taking a power. Then choose the model and
exceptional open before selecting the sites. No uniformity in the
number of copies is demanded from the exceptional open.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.PathGeometry

open Geometry Cluster Systems Asymptotic Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {Λ : Finset (ι → ℕ)} {K : ℕ} {γ σ : ℝ} {pairs : Datum → Prop}
  {S : Scale}

def trivial (S : Scale) : Coefficients S Empty 0 :=
  ⟨fun _ => 1,fun _ _ => 0,Eventually.of_forall fun i => by simp⟩

omit [Nonempty ι] in
theorem exclude_exact (hv : Truncated pairs) (models : Models pairs Λ K) (t : Tuned Λ K σ)
    (L : ℕ → ι → ℕ) (hL : ∀ i j, 0 < L i j) (hm : ∀ i, S.N i = boxSize (L i))
    (P : Retained S ι σ) (hs : ∀ᶠ i in U, P.T i ⊆ sites 0 (L i)) (hf : Free P.V K) :
    False := by
  obtain ⟨C₀,hC⟩ := models.identities S P.V hf
  obtain ⟨r,hr,hgap⟩ := number t (2*C₀+1)
  obtain ⟨M⟩ := hC r hr
  apply excludes M.H hv (M.movement.compare t.positive) S M.positive zero_lt_one
  intro O hO
  obtain ⟨W,B,hB,hW⟩ := M.lift O hO
  refine ⟨((r:ℝ)+2)*B,by positivity,?_⟩
  filter_upwards [hW,P.sample (trivial S) (empty ι) W,hs] with i hi hu hs'
  obtain ⟨p,x,c,had,hp,hx,_,_⟩ := hu
  have hy (j) := hs' (hx j)
  have hw : HasSize (S.N i) 1 x c :=
    ⟨fun j k => by rw [hm]; exact translated_abs (hL i) (hy j) k,fun k => k.elim⟩
  obtain ⟨y,hy',⟨D⟩⟩ := hi p x c had hw
  refine ⟨y,hy',?_⟩
  have he : B ≤ ((r:ℝ)+2)*B := le_mul_of_one_le_left hB (by linarith [Nat.cast_nonneg (α := ℝ) r])
  unfold logSize
  rw [hm i] at hp D ⊢
  exact ⟨D.diag.ample.trans (add_le_add_right he _),D.diag.count.trans he,
    D.first t hr (hL i) hp hy hgap,fun i => i.elim⟩

theorem exclude_congruence (hv : Truncated pairs) (models : Models pairs Λ K)
    (t : Tuned Λ K σ) (hΛ : Path.Window Λ) (hg : 0 < γ)
    (L : ℕ → ι → ℕ) (hL : ∀ i j, 0 < L i j) (hm : ∀ i, S.N i = boxSize (L i))
    (P : Retained S ι σ) (D : Coefficients S (Entries Λ) (Path.complexity Λ))
    (hq : ∀ i, 1 < D.q i) (hf : ∀ i, Path.Fits Λ (sides (L i)) ((D.q i : ℝ)^(1-γ)))
    (hs : ∀ᶠ i in U, P.T i ⊆ sites 0 (L i))
    (hc : ∀ᶠ i in U, ∀ c : Entries Λ → ℤ, (∀ k, (c k : ZMod (D.q i)) = D.v i k) →
      ∀ x ∈ P.T i, (∀ j, evaluate Λ c j (fun a => (x a : ZMod (D.q i))) = 0) ∧
        Rigid Λ (D.q i) K c x) : False := by
  obtain ⟨ρ,hrp,hρ⟩ := exists_rat_btwn (show (0 : ℝ) < min (1/2) (γ/2) by positivity)
  obtain ⟨hr1,hr2⟩ := lt_min_iff.mp hρ
  obtain ⟨N,⟨Q⟩⟩ := precision t.positive hrp (degree_pos hΛ)
  obtain ⟨C₀,hC⟩ := models.congruences S P.V (zero_mem hΛ) ρ
    (by exact_mod_cast hrp) (by rw [← Rat.cast_lt (K := ℝ)]; norm_num; exact hr1) N ⟨Q⟩
  obtain ⟨r,hr,hgap⟩ := number t (fixedCost Λ C₀ + gap ι γ)
  obtain ⟨M⟩ := hC r hr
  have hρ1 : (ρ:ℝ) < 1 := by linarith
  have ht : 0 < gap ι γ := by unfold gap; positivity
  apply excludes M.H hv (M.movement.compare Q t.positive hrp hρ1 (degree_pos hΛ) hΛ) S M.positive ht
  intro O hO
  obtain ⟨W,B,hB,hW⟩ := M.lift O hO
  have hb : 0 ≤ correction ι K r := by unfold correction rate; positivity
  refine ⟨((r:ℝ)+2+correction ι K r)*B,by positivity,?_⟩
  filter_upwards [hW,P.sample D (tests Λ (zero_mem hΛ)) W,hs,hc,S.eventually (Fintype.card Λ)]
    with i hi hu hs' hci hl
  obtain ⟨p,x,c,had,hp,hx,hv',hsize⟩ := hu
  have hy (j) := hs' (hx j)
  have hw : HasSize (S.N i) (Path.complexity Λ+1) x c :=
    ⟨fun j k => by rw [hm]; exact translated_abs (hL i) (hy j) k,hsize⟩
  obtain ⟨y,hy',⟨G⟩⟩ := hi p x c had hw
  refine ⟨y,hy',?_⟩
  have hh : 2*B ≤ ((r:ℝ)+2+correction ι K r)*B :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r]) hB
  have he : B ≤ ((r:ℝ)+2+correction ι K r)*B := by linarith
  have hz (j) (e) : evaluate Λ c e (x j) ≠ 0 := by
    intro h
    apply had.tests j e
    rw [evaluates,h,Int.natAbs_zero]
    exact dvd_zero _
  have hfirst := G.first t hr (Nat.zero_lt_of_lt (S.large i)) hp hl hw
    ⟨0,zero_mem hΛ⟩ hgap
  have ha (j) := hci c hv' _ (hx j)
  unfold logSize
  rw [hm i] at G hfirst ⊢
  exact ⟨G.diag.ample.trans (add_le_add_right he _),G.diag.count.trans he,hfirst,fun j =>
    (G.rest hΛ hB (hL i) (hf i) hg (hq i) hrp hρ1 hr2 hy (fun j => (ha j).1)
      (fun j => (ha j).2) hz j).trans (add_le_add_right hh _)⟩

end BoxMoments.PathGeometry
