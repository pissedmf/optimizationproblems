module

public import BoxMoments.Polynomial.Moving
public import BoxMoments.Counting.PathEndpoint
public import BoxMoments.Moments.PrimePower

/-!
# Reduced fibres over a prime field

After clearing denominators, a reduced tuple has every partial top
coefficient nonzero. The path theorem applies in any larger window
whose length budget fits. No assumption on the number of equations
in the ambient window is required.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι]

namespace Grid

variable [CommRing R] [CommRing S] {Λ Γ : Finset (ι → ℕ)}

def pad (Λ : Finset (ι → ℕ)) (c : Coeff ι R) : Coeff ι R :=
  fun e => if e ∈ Λ then c e else 0

omit [DecidableEq ι] in
theorem value_pad (hs : Λ ⊆ Γ) (c : Coeff ι R) (φ : R →+* S) (x : ι → S) :
    value Γ (pad Λ c) φ x = value Λ c φ x := by
  unfold value
  rw [← sum_subset hs (f := fun e => φ (pad Λ c e) * ∏ i, x i ^ e i)
    (by intro e _ he; simp [pad, he])]
  exact sum_congr rfl fun e he => by simp [pad, he]

theorem rect_sub {r d : ι → ℕ} (hle : ∀ i, r i ≤ d i) : rect r ⊆ rect d :=
  fun _ he => mem_rect.mpr fun i => (mem_rect.mp he i).trans (hle i)

theorem rect_fits {d : ι → ℕ} {L : ι → ℝ} {Q : ℝ} (hl : ∀ i, 1 ≤ L i)
    (h : budget d L univ ≤ Q) : Path.Fits (rect d) L Q :=
  fun _ he => (prod_le_prod₀ (fun i _ => pow_nonneg (zero_le_one.trans (hl i)) _)
    (fun i _ => pow_le_pow_right₀ (hl i) (mem_rect.mp he i))).trans h

end Grid

namespace Path

variable {Λ Γ : Finset (ι → ℕ)} {K q : ℕ} {x : ι → ℤ}

omit [DecidableEq ι] in
theorem Good.pad {c : Coeff ι (ZMod q)} (h : Good Λ (fun _ => [c]) K x)
    (hs : Λ ⊆ Γ) : Good Γ (fun _ => [Grid.pad Λ c]) K x := by
  constructor
  · intro p hp hd f hf
    obtain rfl := List.mem_singleton.mp hf
    rw [Grid.value_pad hs]
    exact h.1 p hp hd _ (List.mem_singleton_self _)
  · intro p inst hd u hu h0 he
    refine h.2 p hd u hu h0 fun f hf => ?_
    obtain rfl := List.mem_singleton.mp hf
    rw [← Grid.value_pad hs]
    exact he _ (List.mem_singleton_self _)

end Path

namespace RationalData

variable {p : ℕ} [Fact p.Prime] {r d H : ι → ℕ} {a : ι → ℤ} {s : ι → Finset ℤ}
  {ε A : ℝ} {K : ℕ} {L : ι → ℝ}

def Reduced (z : ι → ℤ → ZMod p) (x : ι → ℤ) :=
  ∀ J : Finset ι, J.Nonempty → (∑ i ∈ J, z i (x i)) ≠ 0

theorem good_reduced (D : RationalData p r) (c : ι → ZMod p) (t : ZMod p)
    (x : ι → ℤ) (hu : ∀ i, IsUnit ((D.Q i).eval (x i : ZMod p)))
    (ht : total (D.phase c) x = t) (h : Reduced (D.phase c) x) (K : ℕ) :
    Path.Good (Grid.rect r) (fun _ => [D.cleared c t]) K x := by
  refine Path.of_top r (D.cleared c t) x K (D.vanishes c t x hu ht) ?_
  intro J hJ
  rw [atSite, D.top_at_solution c t J x hu ht]
  exact mul_ne_zero (neg_ne_zero.mpr (h J hJ)) (D.remaining_unit J x hu).ne_zero

theorem reduced_count (D : RationalData p r) (hdr : ∀ i, r i ≤ d i)
    (h : Path.Tiled (Grid.rect d) K ε A)
    (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i) (hf : budget d L univ ≤ p)
    (c : ι → ZMod p) (t : ZMod p) (E : Finset (ι → ℤ)) (hs : E ⊆ sites a H)
    (hu : ∀ x ∈ E, ∀ i, IsUnit ((D.Q i).eval (x i : ZMod p)))
    (ht : ∀ x ∈ E, total (D.phase c) x = t) (hr : ∀ x ∈ E, Reduced (D.phase c) x) :
    (E.card : ℝ) ≤ A * volume H ^ ε * ∏ i, sides H i / L i :=
  h.bound p (Fact.out : p.Prime).one_lt
    (fun _ => [Grid.pad (Grid.rect r) (D.cleared c t)]) a H L hl hh
    (Grid.rect_fits hl hf) E hs fun x hx =>
    (D.good_reduced c t x (hu x hx) (ht x hx) (hr x hx) K).pad (Grid.rect_sub hdr)

theorem reduced_moment {β : Type*} [DecidableEq β] (D : RationalData p r)
    (hdr : ∀ i, r i ≤ d i) (h : Path.Tiled (Grid.rect d) K ε A)
    (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i) (hf : budget d L univ ≤ p)
    (hs : ∀ i, s i ⊆ interval (a i) (H i))
    (c : ι → ZMod p) (hu : ∀ i, ∀ x ∈ s i, IsUnit ((D.Q i).eval (x : ZMod p)))
    (l : ι → ℤ → β) (hr : ∀ v ∈ box (labels s l), ∃ σ : ι → Bool,
      ∀ x ∈ box (piece s l v), Reduced (orient σ (D.phase c)) x) (w : ι → ℤ → ℂ) :
    mixed s (D.phase c) w ≤ ((box (labels s l)).card : ℝ) *
      (A * volume H ^ ε * ∏ i, sides H i / L i) * weightMass s w := by
  refine mixed_signed_pieces s _ w l fun v hv => ?_
  obtain ⟨σ, hσ⟩ := hr v hv
  refine ⟨σ, fun t => ?_⟩
  rw [← phase_signed] at hσ ⊢
  have hsub := box_sites (fun i => (piece_subset s l v i).trans (hs i))
  refine D.reduced_count hdr h hl hh hf (signed σ c) t _
    ((filter_subset _ _).trans hsub) ?_ (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx => hσ _ (mem_filter.mp hx).1)
  exact fun _ hx i => hu i _ (mem_piece.mp (mem_box.mp (mem_filter.mp hx).1 i)).1

end RationalData

end BoxMoments
