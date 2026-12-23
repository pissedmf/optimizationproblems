module

public import BoxMoments.Geometry.Signs

/-!
# Excluding positive-power sets of strict sites

The support is chosen first. The model and error for a fixed power
are then fixed, followed by the exceptional open. The arithmetic
selection theorem is invoked only after those choices.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Geometry

open Support Asymptotic Modulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {pairs : Datum → Prop} {d : ι → ℕ} {S : Scale}
variable {b : ℕ} {γ α : ℝ}

theorem exclude_leading (hv : Truncated pairs) (models : Models pairs d)
    (hn : 0 < Fintype.card ι) (ha : 0 < α) (hg : 0 < γ)
    (L : ℕ → ι → ℕ) (hL : ∀ i j, 0 < L i j) (hm : ∀ i, S.N i = boxSize (L i))
    (D : Coefficients S (Grid.rect d) b) (E : Sites ι) (hs : ∀ i, E i ⊆ sites 0 (L i))
    (he : ∀ i, ∀ z ∈ E i, Leading.Strong d (extend d (D.v i)) (L i) γ z) :
    ¬Many S α E := by
  intro h
  have hb : Bounded S E :=
    ⟨1,Eventually.of_forall fun i x hx j => by
      rw [pow_one,hm]; exact translated_abs (hL i) (hs i hx) j⟩
  obtain ⟨R,ht⟩ := obtain_support hb ha h hn
  obtain ⟨C₀,hC⟩ := models S R.V (b+1)
  obtain ⟨r,hr,hgap⟩ := copies R.positive (charge d (b+1) C₀ + γ)
  obtain ⟨M⟩ := hC r hr
  apply excludes M.H hv M.movement.no_negative S M.positive hg
  intro O hO
  obtain ⟨W,B,hB,hW⟩ := M.lift O hO
  refine ⟨((r:ℝ)+3)*B,by positivity,?_⟩
  filter_upwards [hW,R.sample D (partials d) W,ht,D.size,S.eventually (Fintype.card (Grid.rect d))]
    with i hi hi' hte hd hk
  obtain ⟨p,x,c,had,hp,hx,hc,hsize⟩ := hi'
  have hu (j) := hs i (hte (hx j))
  have hw : HasSize (S.N i) (b+1) x c :=
    ⟨fun j k => by rw [hm]; exact translated_abs (hL i) (hu j) k,hsize⟩
  obtain ⟨y,hy,⟨hy'⟩⟩ := hi p x c had hw
  refine ⟨y,hy,?_⟩
  unfold logSize
  rw [hm i] at hp hk hsize hy' ⊢
  exact hy'.negative hr hB hd.1 (hL i) hp hk hu hsize
    (fun j => he _ _ (hte (hx j))) hc had.tests hgap

end BoxMoments.Geometry
