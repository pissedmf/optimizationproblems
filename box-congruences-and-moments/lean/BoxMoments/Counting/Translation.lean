module

public import BoxMoments.Polynomial.Shift

/-!
# Translating an arbitrary box to the origin
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q K : ℕ}

def translate (a : ι → ℤ) (E : Finset (ι → ℤ)) := E.image (fun x => x - a)

omit [DecidableEq ι] in
theorem translate_card (a : ι → ℤ) (E : Finset (ι → ℤ)) :
    (translate a E).card = E.card := card_image_of_injective _
      (fun _ _ h => by simpa using congrArg (· + a) h)

theorem translate_subset {a : ι → ℤ} {H : ι → ℕ} {E : Finset (ι → ℤ)}
    (he : E ⊆ sites a H) : translate a E ⊆ sites 0 H := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine mem_sites.mpr fun i => ?_
  have := mem_interval.mp (mem_sites.mp (he hy) i)
  rw [mem_interval,Pi.sub_apply,Pi.zero_apply]
  omega

variable {d : ι → ℕ} {c : Coeff ι (ZMod q)} {a x : ι → ℤ} {H : ι → ℕ} {γ : ℝ}

theorem atSite_shift (hd : ∀ i, 0 < d i) (J : Finset ι) :
    atSite d (Grid.shift (Grid.rect d) c (fun i => (a i : ZMod q))) J (x-a) =
      atSite d c J x := by
  rw [atSite,Grid.top_shift hd,atSite]
  congr 1
  ext i
  simp

theorem Leading.Strong.translate (hd : ∀ i, 0 < d i) (h : Strong d c H γ x) :
    Strong d (Grid.shift (Grid.rect d) c (fun i => (a i : ZMod q))) H γ (x-a) := by
  unfold Strong
  simp only [atSite_shift hd]
  exact h

namespace Path

def shifted (Λ : Finset (ι → ℕ)) (F : Systems ι q) (a : ι → ℤ) : Systems ι q :=
  fun p => (F p).map fun c => Grid.shift Λ c (fun i => (a i : ZMod q))

theorem Good.translate {Λ : Finset (ι → ℕ)} (hΛ : Window Λ)
    {F : Systems ι q} (h : Good Λ F K x) : Good Λ (shifted Λ F a) K (x-a) := by
  constructor
  · intro p hp hq g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    rw [Grid.value_shift hΛ]
    simpa only [map_intCast,Pi.sub_apply,Int.cast_sub,sub_add_cancel] using
      (show Grid.value Λ f (ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)))
        (fun i => (x i : ZMod (p ^ q.factorization p))) = 0 from h.1 p hp hq f hf)
  · intro p inst hp u hu he hf
    let v := fun i => u i + C (a i : AlgebraicClosure (ZMod p))
    have hv : ∀ i, (v i).natDegree = (u i).natDegree := fun _ => natDegree_add_C
    have hw : ∀ i, (v i).eval 0 = (x i : AlgebraicClosure (ZMod p)) := by
      intro i
      simp [v,he]
    have ht := h.2 p hp v (by simpa only [hv] using hu) hw
    simp only [← hv]
    apply ht
    intro f hg
    have hg' := hf _ (List.mem_map.mpr ⟨f,hg,rfl⟩)
    rw [Grid.value_shift hΛ] at hg'
    simpa only [v,RingHom.comp_apply,map_intCast] using hg'

end Path

end BoxMoments
