module

public import BoxMoments.Curves.Descent
public import BoxMoments.Curves.Eliminate
public import BoxMoments.Curves.Projection

/-!
# A parameter from a path and a relation
-/

@[expose] public section

noncomputable section

open Polynomial Filter

namespace BoxMoments.Curves

variable {K L ι : Type*} [Field K] [Field L] {W : Ultrafilter ι} {x y : ι → K}

def Varies (W : Ultrafilter ι) (x : ι → K) := ∀ c : K, ∀ᶠ i in W, x i ≠ c

theorem Varies.map (hx : Varies W x) (φ : K →+* L) : Varies W (φ ∘ x) := by
  intro c
  by_cases hc : c ∈ Set.range φ
  · obtain ⟨a,rfl⟩ := hc
    exact (hx a).mono fun _ h eq => h (φ.injective eq)
  · exact Eventually.of_forall fun i he => hc ⟨x i,he⟩

theorem Varies.avoid (hx : Varies W x) {P : K[X]} (hp : P ≠ 0) :
    ∀ᶠ i in W, P.eval (x i) ≠ 0 := by
  have hh : ∀ᶠ i in W, ∀ a ∈ {z | P.IsRoot z}, x i ≠ a :=
    (eventually_all_finite (finite_setOfPred_isRoot hp)).mpr fun a _ => hx a
  exact hh.mono fun i hi he => hi (x i) he rfl

def points (hx : Varies W x) (y : ι → K) : Relations K where
  vanishes P := ∀ᶠ i in W, P.evalEval (x i) (y i) = 0
  sub := by
    intro P Q hp hq
    filter_upwards [hp,hq] with i he hf
    rw [evalEval_sub,he,hf,sub_self]
  mul := by intro P Q; simp only [evalEval_mul,mul_eq_zero,Ultrafilter.eventually_or]
  base := by
    intro P
    constructor
    · intro h
      by_contra hp
      obtain ⟨i,he,hf⟩ := (h.and (hx.avoid hp)).exists
      exact hf ((evalEval_C _ _ _).symm.trans he)
    · rintro rfl
      simp

def path {u : K[X]} (hu : 0 < u.natDegree) (v : K[X]) : Relations K where
  vanishes P := aevalAeval u v P = 0
  sub := by intro P Q hp hq; rw [_root_.map_sub,hp,hq,sub_self]
  mul := by intro P Q; rw [_root_.map_mul,mul_eq_zero]
  base := by
    intro P
    rw [aevalAeval_C,← comp_eq_aeval,comp_eq_zero_iff]
    exact or_iff_left fun h => by rw [h.2,natDegree_C] at hu; exact lt_irrefl _ hu

variable [Algebra K L]

def extend (L : Type*) [Field L] [Algebra K L] (P : K[X][X]) :=
  P.map (mapRingHom (algebraMap K L))

theorem extend_ne {P : K[X][X]} (h : P ≠ 0) : extend L P ≠ 0 := by
  have hi : Function.Injective (mapRingHom (algebraMap K L)) :=
    Polynomial.map_injective _ (algebraMap K L).injective
  exact (Polynomial.map_ne_zero_iff hi).mpr h

theorem Relations.Least.extend_iff (hx : Varies W x) {P : K[X][X]}
    (h : Relations.Least (points hx y) P) {u v : L[X]}
    (he : aevalAeval u v (extend L P) = 0) (hu : 0 < u.natDegree) :
    Same W (algebraMap K L ∘ x) (algebraMap K L ∘ y) u v := by
  let φ := algebraMap K L
  have hm : Relations.Least (points (hx.map φ) (φ ∘ y)) (extend L P) := by
    refine ⟨extend_ne h.nz,?_,?_⟩
    · apply Eventually.mono h.eqn
      intro i hi
      change evalEval (φ (x i)) (φ (y i)) (P.map (mapRingHom φ)) = 0
      rw [map_mapRingHom_evalEval,hi,_root_.map_zero]
    · intro Q hq hr
      obtain ⟨F,hf,hd,hs⟩ := project_relation K hq
      exact natDegree_map_le.trans ((h.minimal F hf
        (Eventually.mono hr fun i hi => hs _ _ hi)).trans hd)
  exact fun Q => hm.same (J := path hu v) he Q

/-- A moving path is needed only for a relation on the selected family
whose first coordinates take infinitely many values. -/
def Along (L : Type*) [Field L] [Algebra K L] (W : Ultrafilter ι) (x y : ι → K) :=
  Varies W x → ∀ P : K[X][X], P ≠ 0 → (∀ᶠ i in W, P.evalEval (x i) (y i) = 0) →
    ∃ u v : L[X], 0 < u.natDegree ∧ aevalAeval u v (extend L P) = 0

theorem parameters (L : Type*) [Field L] [Algebra K L] [IsGalois K L] [IsAlgClosed L]
    (ha : Along L W x y) {P : K[X][X]} (hp : P ≠ 0)
    (he : ∀ᶠ i in W, P.evalEval (x i) (y i) = 0) :
    ∃ f g : K[X], ∀ᶠ i in W, ∃ t, f.eval t = x i ∧ g.eval t = y i := by
  by_cases hx : Varies W x
  · obtain ⟨Q,hq⟩ := Relations.choose (I := points hx y) hp he
    obtain ⟨u,v,hu,hh⟩ := ha hx Q hq.nz hq.eqn
    exact parametrize (hq.extend_iff hx hh hu) hu
  · unfold Varies at hx
    push Not at hx
    obtain ⟨c,hc⟩ := hx
    refine ⟨C c,X,?_⟩
    filter_upwards [hc] with i hi
    exact ⟨y i,by simpa using hi.symm,eval_X⟩

end BoxMoments.Curves
