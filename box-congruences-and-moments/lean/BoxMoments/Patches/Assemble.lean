module

public import BoxMoments.Patches.Model

/-!
# Assembling the patch

The two coordinates use one parameter set. The base point belongs to
the original selection and is the image of the new parameter zero.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch

theorem interval_width {x y a : ℤ} {H : ℕ} (hx : x ∈ interval a H) (hy : y ∈ interval a H) :
    |(x : ℚ) - y| ≤ H := by
  rw [mem_interval] at hx hy
  rw [← Int.cast_sub, ← Int.cast_abs]
  exact_mod_cast (show |x-y| ≤ (H : ℤ) from abs_le.mpr ⟨by omega,by omega⟩)

namespace Model

variable {B : Problem} {d D : ℕ} {γ : ℝ} {s : Finset ℤ} {x : ℤ} {U V : ℤ[X]}
    (F : Model B D)

theorem reparam (hs : s ⊆ F.nodes) (hu : liftQ U = F.P.comp (affine x (step s x)))
    (hv : liftQ V = F.Q.comp (affine x (step s x))) (y : ℤ) (hy : y ∈ s) :
    param U V (reindex s x y) = F.point y := by
  apply Prod.ext
  · apply Int.cast_injective (α := ℚ)
    rw [param, ← lift_eval, hu, eval_comp, affine_node hy, F.first y (hs hy)]
  · apply Int.cast_injective (α := ℚ)
    rw [param, ← lift_eval, hv, eval_comp, affine_node hy, F.second y (hs hy)]

theorem produce (h : B.Valid d γ) (hs : s ⊆ F.nodes)
    (hc : D < s.card) (hc' : 1 < s.card)
    (hg : ∀ p ∈ (B.N*F.M).primeFactors, F.Good p s) :
    ∃ W : B.Piece D (realCost D), W.T.card = s.card := by
  obtain ⟨x,hx,hcen⟩ := centre_exists hc
  have hn := Nat.lt_trans Nat.one_pos h.large
  have hprod := (Nat.mul_pos hn F.positive).ne'
  have gM (p : ℕ) (hp : p ∈ F.M.primeFactors) : F.Good p s :=
    hg p (Nat.primeFactors_mono (dvd_mul_left _ _) hprod hp)
  obtain ⟨U,hu⟩ := integral_change F.positive F.intP hx hc' (fun p hp => (gM p hp).1)
  obtain ⟨V,hv⟩ := integral_change F.positive F.intQ hx hc' (fun p hp => (gM p hp).2.1)
  have he := F.reparam hs hu hv
  have hsite (i : ℤ) (hi : i ∈ s) :=
    mem_product.mp (h.sites (F.included i (hs hi)))
  have hr (p : ℕ) (hp : p ∈ B.N.primeFactors) (t : Form × ℕ) (ht : t ∈ B.rules p) :
      identityMod (p^t.2) t.1 U V := by
    let : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    have hj := hg p (Nat.primeFactors_mono (dvd_mul_right _ _) hprod hp)
    exact test_identity hu hv (step_local hx hc' (hj.2.2 t ht))
  let T := s.image (reindex s x)
  have hmem : 0 ∈ T := mem_image.mpr ⟨x,hx,by simp [reindex]⟩
  refine ⟨⟨U,V,T,hmem,?_,?_,?_,?_,?_,?_⟩,card_image_of_injOn (reindex_inj _ _)⟩
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    rw [he _ hy]
    exact F.included _ (hs hy)
  · intro i hi j hj heq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    rw [he _ hy,he _ hz] at heq
    exact congrArg _ (F.distinct (hs hy) (hs hz) heq)
  · refine centre_small hcen F.degP ?_ hu
    intro y hy
    rw [F.first _ (hs hy), F.first _ (hs hx)]
    exact interval_width (hsite _ hy).1 (hsite _ hx).1
  · refine centre_small hcen F.degQ ?_ hv
    intro y hy
    rw [F.second _ (hs hy), F.second _ (hs hx)]
    exact interval_width (hsite _ hy).2 (hsite _ hx).2
  · exact assemble_identity hn fun p hp =>
      hr p hp (B.G, B.N.factorization p) (by simp [Problem.rules,hp])
  · exact fun p hp t ht => hr p hp t (by simp [Problem.rules,hp,ht])

end Model

end BoxMoments.Patch
