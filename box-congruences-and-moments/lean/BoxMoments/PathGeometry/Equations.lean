module

public import BoxMoments.Geometry.Choice
public import BoxMoments.Systems.Exact

/-!
# Exact equations on the retained family

Insert the equations from the large-modulus case among the generators
of the prime ideal of the support. This does not change the ideal. In
each relevant specialization it gives a point outside the path locus.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.PathGeometry

open Asymptotic Support Geometry Systems

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : Scale} {σ : ℝ}
  {K : ℕ} {Λ : Finset (ι → ℕ)}

abbrev Geo := AlgebraicClosure ℚ

def Free (V : Fibre S ι) (K : ℕ) : Prop :=
  ∀ᶠ i in U, ∃ x, V.contains i x ∧
    ∀ u : ι → Polynomial Geo, (∀ j, (u j).natDegree ≤ K) →
    (∀ j, (u j).eval 0 = (x j : Geo)) →
    (∀ F ∈ V.equations, eval₂ (Int.castRingHom (Polynomial Geo)) u (specialize F i) = 0) →
    ∀ j, (u j).natDegree = 0

theorem enlarge (R : Retained S ι σ) (G : κ → MvPolynomial ι S.source)
    (h : ∀ᶠ i in U, ∀ x ∈ R.T i, ∀ j, eval x (specialize (G j) i) = 0) :
    ∃ P : Retained S ι σ, P.T = R.T ∧ ∀ j, G j ∈ P.V.equations := by
  classical
  let F := R.V.equations ∪ univ.image G
  have he : idealOf F = R.V.ideal := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.image_mono ?_))
    · rintro _ ⟨g,hg,rfl⟩
      rcases mem_union.mp hg with hv|ht
      · exact Ideal.subset_span ⟨g,hv,rfl⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      rw [R.matchIdeal]
      exact (R.bound.vanishes R.stable.subset (G j)).mpr
        (h.mono fun i hi x hx => hi x hx j)
    · exact fun _ hg => mem_union_left _ hg
  let V : Fibre S ι := ⟨F,by rw [he]; exact R.V.prime,by rw [he]; exact R.V.varying,
    by rw [he]; exact R.V.dense⟩
  have ho : ∀ᶠ i in U, ∀ x ∈ R.T i, V.contains i x := by
    filter_upwards [h,R.onFibre] with i hi hb x hx g hg
    rcases mem_union.mp hg with hv|ht
    · exact hb x hx g hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact hi x hx j
  exact ⟨{R with V := V,matchIdeal := he.trans R.matchIdeal,onFibre := ho},rfl,
    fun j => mem_union_right _ (mem_image_of_mem G (mem_univ j))⟩

def equation (v : Entries Λ → S.source) (j : Λ) : MvPolynomial ι S.source :=
  ∑ e : Λ, C (v (j,e)) * monomials Λ X e

theorem read_equation {A : Type*} [CommRing A] (v : Entries Λ → S.source)
    (i : ℕ) (j : Λ) (x : ι → A) :
    eval₂ (Int.castRingHom A) x (specialize (equation v j) i) =
      evaluate Λ (S.read i ∘ v) j x := by
  change eval₂Hom _ x _ = _
  simp [specialize,equation,monomials,evaluate,linear,map_sum,map_prod]
  exact sum_congr rfl fun e _ => congrArg (· * _) (map_intCast (eval₂Hom (Int.castRingHom A) x) _)

theorem retain (R : Retained S ι σ) (w : ℕ → Entries Λ → ℤ)
    (hw : ∀ᶠ i in U, (∀ j, (w i j).natAbs ≤ S.N i ^ Path.complexity Λ) ∧
      ∀ x ∈ R.T i, Exact Λ K (w i) x) :
    ∃ P : Retained S ι σ, P.T = R.T ∧ Free P.V K := by
  let v (j : Entries Λ) : S.source :=
    ⟨fun i => w i j,_,rfl,Path.complexity Λ,hw.mono fun _ h => h.1 j⟩
  have h (i : ℕ) (j : Λ) (x : ι → ℤ) :
      eval x (specialize (equation v j) i) = evaluate Λ (w i) j x := by
    simpa [specialize,equation,monomials,evaluate,linear,map_sum,map_prod] using
      (show evaluate Λ (S.read i ∘ v) j x = evaluate Λ (w i) j x from rfl)
  obtain ⟨P,he,hP⟩ := enlarge R (equation v) (hw.mono fun i hi x hx j =>
    (h i j x).trans ((hi.2 x hx).1 j))
  obtain ⟨x,hx⟩ := P.stable.many.site
  refine ⟨P,he,?_⟩
  filter_upwards [hw,hx,P.onFibre] with i hi hx' hp
  refine ⟨x i,hp _ hx',?_⟩
  rw [he] at hx'
  intro u hu hu' h0
  apply (hi.2 _ hx').2 u hu hu'
  intro j
  exact (read_equation v i j u).symm.trans (h0 _ (hP j))

end BoxMoments.PathGeometry
