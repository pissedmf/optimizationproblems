module

public import BoxMoments.Curves.Recover

/-!
# Transition functions between parametrizations

A rational change of parameter between two polynomial images is
polynomial. Preserving the positive degree of one coordinate forces
the change of parameter to be affine.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Curves

variable {K : Type*} [Field K] {p q a b : K[X]} {s : Set K} {g : K → K}

theorem identity_of_transition (hs : s.Infinite)
    (he : ∀ t ∈ s, a.eval t = g t * b.eval t) (hp : ∀ t ∈ s, q.eval (g t) = p.eval t) :
    clear q a b = p * b^q.natDegree := by
  apply eq_of_infinite_eval_eq
  refine hs.mono fun t ht => ?_
  have hm : aeval t a = g t * aeval t b := by simpa only [self_aeval] using he t ht
  have hh := map_clear (aeval t) q hm
  change eval t _ = eval t _
  rw [self_aeval,self_aeval,self_aeval,hp t ht] at hh
  rwa [eval_mul,eval_pow]

theorem transition (hs : s.Infinite) (hn : 0 < p.natDegree)
    (hd : q.natDegree = p.natDegree) (hb : ∀ t ∈ s, b.eval t ≠ 0)
    (he : ∀ t ∈ s, a.eval t = g t * b.eval t) (hp : ∀ t ∈ s, q.eval (g t) = p.eval t) :
    ∃ A B : K, ∀ t ∈ s, g t = A*t+B := by
  obtain ⟨t,ht⟩ := hs.nonempty
  have hne : b ≠ 0 := fun hz => hb t ht (by rw [hz,eval_zero])
  have hi : inc K b ≠ 0 := RatFunc.algebraMap_ne_zero hne
  let x := inc K a / inc K b
  let i := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  have hx : i a = x * i b := (div_mul_cancel₀ _ hi).symm
  have hf : aeval x q = inc K p := by
    apply mul_right_cancel₀ (pow_ne_zero q.natDegree hi)
    change _ * i b ^ _ = i p * i b ^ _
    rw [← map_clear i q hx,identity_of_transition hs he hp,_root_.map_mul,_root_.map_pow]
  obtain ⟨f,hf'⟩ := poly_of_aeval (hd.symm ▸ hn) hf
  have hcomp : q.comp f = p := by
    apply RatFunc.algebraMap_injective K
    rw [comp_eq_aeval,← aeval_algebraMap_apply]
    exact hf'.symm ▸ hf
  have hdeg := congrArg natDegree hcomp
  rw [natDegree_comp,hd] at hdeg
  have hd1 : f.natDegree = 1 := Nat.eq_of_mul_eq_mul_left hn (hdeg.trans (mul_one _).symm)
  have heq : a = f*b := by
    apply RatFunc.algebraMap_injective K
    rw [_root_.map_mul]
    exact hx.trans (congrArg (· * i b) hf'.symm)
  obtain ⟨A,B,hf₁⟩ := exists_eq_X_add_C_of_natDegree_le_one hd1.le
  refine ⟨A,B,fun z hz => ?_⟩
  have hze := he z hz
  rw [heq,eval_mul,hf₁,eval_add,eval_mul,eval_C,eval_X,eval_C] at hze
  exact mul_right_cancel₀ (hb z hz) hze.symm

theorem eval_sub_two (a b : K[X]) (t : K) (P : K[X][X]) :
    (aevalAeval a b P).eval t = P.evalEval (a.eval t) (b.eval t) := by
  simpa only [self_aeval,coe_aevalAeval_eq_evalEval] using sub_two (aeval t) a b P

def Sites (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    (p q : L[X]) (a b : L[X][X]) : Set L :=
  {t | p.eval t ∈ Set.range (algebraMap K L) ∧ q.eval t ∈ Set.range (algebraMap K L) ∧
    b.evalEval (p.eval t) (q.eval t) ≠ 0 ∧
    a.evalEval (p.eval t) (q.eval t) = t * b.evalEval (p.eval t) (q.eval t)}

variable {L : Type*} [Field L] [Algebra K L] {f g' : L[X]} {A B : L[X][X]}

theorem fixes (σ : L ≃ₐ[K] L) {x : L} (h : x ∈ Set.range (algebraMap K L)) :
    σ x = x := by
  obtain ⟨v,rfl⟩ := h
  exact σ.commutes _

theorem conjugate (σ : L ≃ₐ[K] L) (hs : (Sites K f g' A B).Infinite)
    (hf : 0 < f.natDegree) :
    ∃ m c : L, ∀ t ∈ Sites K f g' A B, σ t = m*t+c := by
  let φ := σ.toRingEquiv.toRingHom
  let r (P : L[X][X]) := aevalAeval f g' (P.map (mapRingHom φ))
  have hr (t : L) (ht : t ∈ Sites K f g' A B) (P : L[X][X]) :
      (r P).eval t = σ (P.evalEval (f.eval t) (g'.eval t)) := by
    have hh := map_mapRingHom_evalEval φ P (f.eval t) (g'.eval t)
    rw [show φ _ = _ from fixes σ ht.1,show φ _ = _ from fixes σ ht.2.1] at hh
    unfold r
    rw [eval_sub_two]
    exact hh
  refine transition (a := r A) (b := r B) (q := f.map φ) hs hf (natDegree_map _) ?_ ?_ ?_
  · intro t ht
    rw [hr t ht]
    exact (map_ne_zero_iff _ σ.injective).mpr ht.2.2.1
  · intro t ht
    rw [hr t ht,hr t ht,ht.2.2.2,_root_.map_mul]
  · intro t ht
    change eval (φ t) _ = _
    rw [eval_map_apply]
    exact fixes σ ht.1

end BoxMoments.Curves
