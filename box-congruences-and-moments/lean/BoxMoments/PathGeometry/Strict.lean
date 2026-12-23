module

public import BoxMoments.PathGeometry.Exclude
public import BoxMoments.Geometry.Leading

/-!
# The strict path estimate from fixed geometric models

The split at the polynomial bound for q takes place after choosing
the support. The tests for small moduli use lifts avoiding the final
exceptional open. Large moduli supply exact equations of bounded height.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.PathGeometry

open Geometry Systems Support Asymptotic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {Λ : Finset (ι → ℕ)} {K : ℕ} {ε α γ : ℝ} {pairs : Datum → Prop}
  {S : Scale}

theorem exclude (hv : Truncated pairs) (models : Models pairs Λ K)
    (t : Tuned Λ K (α/(2*Fintype.card ι^2))) (hΛ : Path.Window Λ) (ha : 0 < α) (hg : 0 < γ)
    (L : ℕ → ι → ℕ) (hL : ∀ i j, 0 < L i j) (hm : ∀ i, S.N i = boxSize (L i))
    (E : Sites ι) (hs : ∀ i, E i ⊆ sites 0 (L i)) (q : ℕ → ℕ) (hq : ∀ i, 1 < q i)
    (F : ∀ i, Path.Systems ι (q i))
    (hf : ∀ i, Path.Fits Λ (sides (L i)) ((q i : ℝ)^(1-γ)))
    (he : ∀ i, ∀ x ∈ E i, Path.Good Λ (F i) K x) : ¬Many S α E := by
  intro h
  have habs (i) x (hx : x ∈ E i) j : (x j).natAbs ≤ S.N i := by
    rw [hm]; exact translated_abs (hL i) (hs i hx) j
  have hb : Bounded S E := ⟨1,Eventually.of_forall fun i x hx j =>
    by rw [pow_one]; exact habs i x hx j⟩
  obtain ⟨P,hP⟩ := obtain_support hb ha h Fintype.card_pos
  have hT : ∀ᶠ i in U, P.T i ⊆ sites 0 (L i) := hP.mono fun i hi => hi.trans (hs i)
  have hn (i) : NeZero (q i) := ⟨(Nat.zero_lt_of_lt (hq i)).ne'⟩
  choose v hv' using fun i => @compress ι _ (q i) (hn i) Λ (F i) K
  have hd : ∀ᶠ i in U, q i ≤ S.N i ^ Path.complexity Λ ∨ S.N i ^ Path.complexity Λ < q i :=
    Eventually.of_forall fun _ => le_or_gt _ _
  rcases Ultrafilter.eventually_or.mp hd with hu|hu
  · let D : Coefficients S (Entries Λ) (Path.complexity Λ) :=
      ⟨q,v,hu.mono fun i hi => ⟨Nat.zero_lt_of_lt (hq i),hi⟩⟩
    apply exclude_congruence hv models t hΛ hg L hL hm P D hq hf hT
    filter_upwards [hP] with i hi c hc x hx
    exact hv' i c hc x (he _ _ (hi hx))
  have hw : ∀ᶠ i in U, ∃ w : Entries Λ → ℤ, (∀ j, (w j).natAbs ≤ S.N i ^ Path.complexity Λ) ∧
      ∀ x ∈ P.T i, Exact Λ K w x := by
    filter_upwards [hu,hP,S.eventually Λ.card.factorial] with i hi ht hm'
    let := hn i
    let c := fun j => ((v i j).val : ℤ)
    have hc (j) : (c j : ZMod (q i)) = v i j := by simp [c]
    exact exact_equations hm' (fun x hx => habs i _ (ht hx)) hi
      (fun x hx => hv' i c hc x (he _ _ (ht hx)))
  obtain ⟨w,hw'⟩ := Asymptotic.select hw
  obtain ⟨P',ht,hfree⟩ := retain P w hw'
  rw [← ht] at hT
  exact exclude_exact hv models t L hL hm P' hT hfree

theorem strict (hv : Truncated pairs) (models : Models pairs Λ (Path.cutoff Λ ε))
    (hΛ : Path.Window Λ) (he : 0 < ε) :
    ∃ A, Path.Strict Λ (Path.cutoff Λ ε) (ε/2) (ε/4) A := by
  classical
  by_contra! h
  let K := Path.cutoff Λ ε
  have failure (i : ℕ) :
      ∃ (L : ι → ℕ) (E : Finset (ι → ℤ)) (q : ℕ) (F : Path.Systems ι q),
        (∀ j, 0 < L j) ∧ i+2 < boxSize L ∧ E ⊆ sites 0 L ∧ 1 < q ∧
        Path.Fits Λ (sides L) ((q:ℝ)^(1-ε/4)) ∧ (∀ x ∈ E, Path.Good Λ F K x) ∧
        ((i+2 : ℕ) : ℝ) * volume L ^ (ε/2) < E.card := by
    by_contra hn
    apply h ((i+2 : ℕ) : ℝ)
    refine ⟨Nat.cast_nonneg _,?_⟩
    intro q hq F a L hL hf E hE hg
    by_contra! hc
    apply hn
    have hl := large_box hL hE (by positivity) hc
    refine ⟨L,translate a E,q,Path.shifted Λ F a,hL,hl,translate_subset hE,hq,hf,?_,
      by rwa [translate_card]⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (hg z hz).translate hΛ
  choose L E q F hL hl hs hq hf hg hc using failure
  let S : Scale := ⟨fun i => boxSize (L i),fun i => by have := hl i; omega,
    fun i => by have := hl i; omega⟩
  exact exclude hv models (tune Λ he) hΛ (by positivity) (by positivity) L hL (fun _ => rfl)
    E hs q hq F hf hg (many_of_failure S E L (fun _ => rfl) hc)

end BoxMoments.PathGeometry
