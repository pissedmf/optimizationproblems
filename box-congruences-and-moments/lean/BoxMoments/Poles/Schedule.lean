module

public import BoxMoments.Poles.Separate

/-!
# Choosing all the evaluations before visiting any pole

At round b consider all finite loci after the first b evaluations.
One more condition on each block removes every point in those loci
other than the original tuple. In an infinite locus the next pole may
be taken anywhere, so no control of its isolated points is necessary.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Poles

variable {ι k σ : Type*} [Field k] {n : ι → ℕ}

def agrees (a : Vector n k) (w : ℕ → Vector n k) (b : ℕ) (x : Vector n k) :=
  ∀ t < b, ∀ i, pairing (x i) (w t i) = pairing (a i) (w t i)

def slice (a : Vector n k) (w : ℕ → Vector n k) (b : ℕ) (V : Set (Vector n k)) :=
  {x ∈ V | agrees a w b x}

def Schedule (a : Vector n k) (V : σ → Set (Vector n k)) (w : ℕ → Vector n k) (m : ℕ) :=
  ∀ b < m, ∀ j, (slice a w b (V j)).Finite → ∀ x ∈ slice a w (b+1) (V j), x = a

variable [Finite σ] [Infinite k]

theorem choose_next (a : Vector n k) (V : σ → Set (Vector n k)) :
    ∃ v : Vector n k, ∀ j, (V j).Finite → ∀ x ∈ V j,
      (∀ i, pairing (x i) (v i) = pairing (a i) (v i)) → x = a := by
  let J := {j // (V j).Finite}
  have hf : (⋃ j : J, V j.val).Finite := Set.finite_iUnion (fun j => j.property)
  obtain ⟨v,hv⟩ := separate_blocks hf a
  exact ⟨v,fun j hj x hx => hv x (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩)⟩

theorem schedule (a : Vector n k) (V : σ → Set (Vector n k)) (m : ℕ) :
    ∃ w, Schedule a V w m := by
  induction m with
  | zero => exact ⟨0,fun b hb => (Nat.not_lt_zero b hb).elim⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,hv⟩ := choose_next a (fun j => slice a w m (V j))
    let u := Function.update w m v
    have he (b) (hb : b ≤ m) (j) : slice a u b (V j) = slice a w b (V j) := by
      ext x
      have hi (t : ℕ) (ht : t < b) : u t = w t := Function.update_of_ne (by omega) _ _
      exact and_congr_right fun _ => ⟨fun h t ht => hi t ht ▸ h t ht,
        fun h t ht => (hi t ht).symm ▸ h t ht⟩
    refine ⟨u,fun b hb j => ?_⟩
    rw [he b (by omega)]
    by_cases hbm : b = m
    · subst b
      intro hf x hx
      apply hv j hf x
      · rw [← he m le_rfl]
        exact ⟨hx.1,fun t ht => hx.2 t (by omega)⟩
      simpa [u] using hx.2 m (Nat.lt_succ_self m)
    rw [he (b+1) (by omega)]
    exact hw b (by omega) j

end BoxMoments.Poles
