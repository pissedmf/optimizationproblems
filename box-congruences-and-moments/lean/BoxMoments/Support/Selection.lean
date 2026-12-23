module

public import BoxMoments.Support.Tests

/-!
# One tuple meeting every condition

The size exponent, support, chart, tests, number of copies and final
principal open are all fixed before choosing any lifts. The same tuple
meets the congruence, distinctness, chart and diagonal requirements.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.Support

open Asymptotic

variable {ι κ L J : Type*} [Fintype ι] [Fintype κ] [Fintype L] [Fintype J]
variable {S : Scale} {E T : Sites ι} {t β σ : ℝ}

/-- A witness at a single finite index. The lifts are recorded by the
nonnegative multipliers k rather than a bound for their maximum. -/
structure Sample (V : Finset (ι → ℤ)) (X : ℝ) (q : ℤ) (F : MvPolynomial ι ℤ)
    (B : Tests ι κ L) (P : MvPolynomial (Variables J ι κ) ℤ)
    (p : ℕ) (x : J → ι → ℤ) (c : κ → ℤ) : Prop where
  prime : p.Prime
  large : X < p
  away : ¬p ∣ q.natAbs
  sites : ∀ j, x j ∈ V
  distinct : Function.Injective x
  same : ∀ j k, residue p (x j) = residue p (x k)
  chart : ∀ j, ¬p ∣ (eval (x j) F).natAbs
  clean : ∀ j l, ¬p ∣ (B.eval l (x j) c).natAbs
  allowed : atTuple P x c ≠ 0

omit [Fintype κ] [Fintype L] in
theorem distinct {h : Bounded S E} {z : J → ℕ → ι → ℤ}
    (hz : ∀ j, On (z j) E) (hinj : Function.Injective (h.reading.value ∘ z)) :
    ∀ᶠ i in U, Function.Injective (fun j => z j i) := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases hjk : j = k
  · exact Eventually.of_forall fun _ _ => hjk
  by_contra! he
  apply hjk
  apply hinj
  change h.coordinate (z j) = h.coordinate (z k)
  rw [h.coordinate_eq (hz j),h.coordinate_eq (hz k)]
  funext u
  exact Scale.reduce_equal.mpr (he.mono fun _ hi => congrFun hi.1 u)

variable {h : Bounded S E}

theorem Stable.choose (ht : Stable S h.reading T t β) (hs : 0 < σ)
    (hgap : Fintype.card ι * σ < β) (q : S.source) (hq : S.reduce q ≠ 0)
    (a : κ → S.source) (F : MvPolynomial ι S.source)
    (hf : MvPolynomial.map S.reduce F ∉ h.reading.relations T) (B : Tests ι κ L)
    (P : MvPolynomial (Variables J ι κ) S.source)
    (ho : ∃ x c, (∀ j, x j ∈ Locus h.reading T) ∧ atTuple (MvPolynomial.map S.reduce P) x c ≠ 0) :
    ∃ k : κ → ℕ, ∀ᶠ i in U, ∃ p x,
      Sample (T i) ((S.N i : ℝ)^σ) (S.read i q) (specialize F i) B (specialize P i)
        p x (fun j => S.read i (a j) + (k j : ℤ) * S.read i q) := by
  classical
  have hb : 0 ≤ β := le_trans (by positivity) hgap.le
  have hqf : MvPolynomial.map S.reduce (C q * F) ∉ h.reading.relations T := by
    rw [map_mul,map_C,Ideal.unit_mul_mem_iff_mem _ (IsUnit.map C (isUnit_iff_ne_zero.mpr hq))]
    exact hf
  obtain ⟨p,V,hV,he⟩ := ht.collide_on hs hgap (C q * F) hqf
  have ha : ∀ᶠ i in U, ∀ z ∈ V i, (¬p i ∣ (S.read i q).natAbs) ∧
      ¬p i ∣ (eval z (specialize F i)).natAbs := by
    filter_upwards [hV.clean] with i hi z hz
    have hh := hi z hz
    simp only [specialize,map_mul,map_C,eval_C,Int.natAbs_mul] at hh
    exact ⟨fun hd => hh (dvd_mul_of_dvd_left hd _),fun hd => hh (dvd_mul_of_dvd_right hd _)⟩
  obtain ⟨y,hy⟩ := hV.many.site
  have hu : UnitAt p q :=
    unit_iff.mpr ((ha.and hy).mono fun _ hi => (hi.1 _ hi.2).1)
  obtain ⟨_,_,hx,ho⟩ := ho
  obtain ⟨z,hz,hinj,hP⟩ := ht.tensor hb hV.subset he hx ho
  have hz' (j : J) := (hz j).mono (hV.subset.trans ht.subset)
  let rows (j : J) := h.row (z j) (hz' j)
  have eq : h.reading.value ∘ z = (fun j => S.reduce ∘ rows j) :=
    funext fun j => h.coordinate_eq (hz' j)
  rw [eq] at hP
  obtain ⟨k,hk⟩ := B.simultaneous (hV.places hs) hu rows a P hP
  refine ⟨k,?_⟩
  filter_upwards [hV.prime,hV.large,unit_iff.mp hu,hV.subset,hV.same,ha,hk,
    distinct hz' hinj,eventually_all.mpr hz] with i hpr hl hq' hvt heq hc hlift hi hm
  have hw : (fun j => S.read i (a j) + (k j : ℤ) * S.read i q) =
      S.read i ∘ lift a q k := by
    funext j
    rw [Function.comp_apply,lift,map_add,map_mul,map_natCast]
  rw [hw]
  exact ⟨p i,fun j => z j i,hpr,hl,hq',fun j => hvt (hm j),hi,
    fun j k => heq _ (hm j) _ (hm k),fun j => (hc _ (hm j)).2,hlift.2,hlift.1⟩

end BoxMoments.Support
