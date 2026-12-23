module

public import BoxMoments.Clustered.Table

/-!
# Equations over the ground field

The coefficient read from a cleared row is a polynomial function
of the scalar coordinates. Consequently the same finite order
conditions hold at every extension point of the locus.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Clustered

open Dimension Systems Expansion

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}

def OnLocus {σ R : Type*} [CommRing R] (V : Set (σ → k)) (f : k →+* R) (x : σ → R) : Prop :=
  ∀ Q : MvPolynomial σ k, (∀ y ∈ V, MvPolynomial.eval y Q = 0) →
    MvPolynomial.eval₂Hom f x Q = 0

namespace Table

variable (T : Table S p) {R A : Type*} [CommRing R] [CommRing A]

def scaled (f : k →+* R) (l : Entries Λ) := (T.c l).map f

def output (f : k →+* R) (x : Variables S.n → R) (j : Λ) : R[X] :=
  row (X ^ S.A p) (T.scaled f) j (T.read f x)

theorem read_map (f : k →+* R) (x : Variables S.n → R) (g : R →+* A) (i : ι) :
    (T.read f x i).map g = T.read (g.comp f) (g ∘ x) i := linear_map _ _ _ _

theorem scaled_map (f : k →+* R) (g : R →+* A) (l : Entries Λ) :
    (T.scaled f l).map g = T.scaled (g.comp f) l := Polynomial.map_map _ _ _

theorem output_map (f : k →+* R) (x : Variables S.n → R) (g : R →+* A) (j : Λ) :
    (T.output f x j).map g = T.output (g.comp f) (g ∘ x) j := by
  change Polynomial.mapRingHom g (row _ _ _ _) = _
  rw [map_row,output,map_pow,show Polynomial.mapRingHom g X = X from Polynomial.map_X _]
  congr 1
  · exact funext (T.scaled_map f g)
  exact funext (T.read_map f x g)

def constraint (j : Λ) (n : ℕ) : MvPolynomial (Variables S.n) k :=
  (T.output MvPolynomial.C MvPolynomial.X j).coeff n

theorem evaluates (f : k →+* R) (x : Variables S.n → R) (j : Λ) (n : ℕ) :
    MvPolynomial.eval₂Hom f x (T.constraint j n) = (T.output f x j).coeff n := by
  rw [constraint,← coeff_map,T.output_map]
  have he : (MvPolynomial.eval₂Hom f x).comp MvPolynomial.C = f :=
    RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have hu : MvPolynomial.eval₂Hom f x ∘ MvPolynomial.X = x :=
    funext (MvPolynomial.eval₂Hom_X' _ _)
  rw [he,hu]

theorem holds {f : k →+* R} {x : Variables S.n → R}
    (hx : OnLocus S.locus f x) (j : Λ) (n : ℕ) (hn : n < S.m p + S.A p * (Cluster.degree Λ+1)) :
    (T.output f x j).coeff n = 0 := by
  rw [← T.evaluates]
  refine hx _ fun y hy => ?_
  change MvPolynomial.eval₂Hom (RingHom.id _) y _ = _
  rw [T.evaluates,output,show T.scaled (RingHom.id k) = T.c by
    funext l; rw [scaled,Polynomial.map_id]]
  exact T.equation hy j n hn

theorem read_add (f : k →+* R) (x y : Variables S.n → R) :
    T.read f (x+y) = T.read f x + T.read f y := by
  funext i
  exact linear_add _ _ (fun j => x ⟨i,j⟩) (fun j => y ⟨i,j⟩)

theorem read_base (f : k →+* R) (i : ι) :
    (T.base i).map f = T.read f (f ∘ S.initial) i := by
  exact linear_read (T.b i) (fun j => S.initial ⟨i,j⟩) f

end Table

end BoxMoments.Clustered
