module

public import BoxMoments.Patches.Span

/-!
# Widths independent of interval origins
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Patch

variable {ι κ : Type*} {E : Finset ι} {T : Finset κ}
  {f : ι → ℤ} {s : Finset ℤ} {P : ℤ[X]} {H K d : ℕ}

def Spread (E : Finset ι) (f : ι → ℤ) (H : ℕ) :=
  ∀ x ∈ E, ∀ y ∈ E, (f x - f y).natAbs < H

theorem Spread.pos (h : Spread E f H) (he : E.Nonempty) : 0 < H := by
  obtain ⟨x,hx⟩ := he
  simpa using h x hx x hx

theorem Spread.enclose (h : Spread E f H) : ∃ a, ∀ i ∈ E, f i ∈ interval a H := by
  rcases E.eq_empty_or_nonempty with rfl | he
  · exact ⟨0,by simp⟩
  obtain ⟨x,hx,hm⟩ := E.exists_min_image f he
  refine ⟨f x-1,?_⟩
  intro i hi
  rw [mem_interval]
  have := hm i hi
  have := h i hi x hx
  omega

theorem Spread.pull (h : Spread E f H) (g : κ → ι) (hg : ∀ t ∈ T, g t ∈ E) :
    Spread T (fun t => f (g t)) H :=
  fun x hx y hy => h _ (hg x hx) _ (hg y hy)

theorem Spread.subset (h : Spread E f H) {U : Finset ι} (hu : U ⊆ E) :
    Spread U f H := fun _ hx _ hy => h _ (hu hx) _ (hu hy)

theorem Spread.box {U : SiteSet} (h : Spread U Prod.fst H) (h' : Spread U Prod.snd K) :
    ∃ a b, U ⊆ interval a H ×ˢ interval b K := by
  obtain ⟨a,ha⟩ := h.enclose
  obtain ⟨b,hb⟩ := h'.enclose
  exact ⟨a,b,fun _ hz => mem_product.mpr ⟨ha _ hz,hb _ hz⟩⟩

theorem Spread.leading (h : Spread s (fun i => P.eval i) H) (hp : 0 < P.natDegree)
    (hd : P.natDegree ≤ d) (hs : d < s.card) {x y : ℤ} (hx : x ∈ s) (hy : y ∈ s) :
    P.leadingCoeff.natAbs * ((x-y).natAbs+1) ≤ 3*(d+1)*H := by
  obtain ⟨a,ha⟩ := h.enclose
  exact (leading_span hp (hd.trans_lt hs) ha hx hy).trans (by gcongr)

theorem Spread.parameter (h : Spread s (fun i => P.eval i) H) (hp : 0 < P.natDegree)
    (hd : P.natDegree ≤ d) (hs : d < s.card) :
    Spread s id (3*(d+1)*H) := by
  have hn : P ≠ 0 := fun he => by simp [he] at hp
  have hu := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hn)
  exact fun _ hx _ hy => (Nat.le_mul_of_pos_left _ hu).trans (h.leading hp hd hs hx hy)

theorem exact_span (hs : s.Nonempty) :
    ∃ B, Spread s id B ∧ ∃ x ∈ s, ∃ y ∈ s, B = (x-y).natAbs+1 := by
  obtain ⟨⟨x,y⟩,ht,hm⟩ := (s ×ˢ s).exists_max_image
    (fun z => (z.1-z.2).natAbs) (hs.product hs)
  exact ⟨_,fun a ha b hb => Nat.lt_succ_of_le (hm (a,b) (mem_product.mpr ⟨ha,hb⟩)),
    x,(mem_product.mp ht).1,y,(mem_product.mp ht).2,rfl⟩

end BoxMoments.Patch
