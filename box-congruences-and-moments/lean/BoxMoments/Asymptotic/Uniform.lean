module

public import BoxMoments.Asymptotic.Coordinates

/-!
# Uniform rational parameters on a supported set
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset

namespace BoxMoments.Asymptotic

/-- The common denominator, both numerators and all the rational
parameters use the same bound. The coordinates refer to the shifted box. -/
def Found (E : Finset (ℤ × ℤ)) (D B : ℕ) (T : ℝ) :=
  ∃ (P Q : ℤ[X]) (d : ℤ), 0 < d ∧ d.natAbs ≤ B ∧
    P.natDegree ≤ D ∧ Q.natDegree ≤ D ∧ SmallCoefficients B P ∧ SmallCoefficients B Q ∧
    ∃ s ⊆ E, T ≤ (s.card : ℝ) ∧ ∀ z ∈ s, Represents B P Q d z

namespace Plane

variable (F : Plane) {D : ℕ}

theorem rational_pair {f g : F.S.ground[X]} {d : F.S.source} {p q : F.S.source[X]}
    (hp : p.map F.S.value = C (F.S.value d) * f.map F.S.ground.subtype)
    (hq : q.map F.S.value = C (F.S.value d) * g.map F.S.ground.subtype)
    (z : F.Site) (t : F.S.ground) (hf : f.eval t = F.leftValue z)
    (hg : g.eval t = F.rightValue z) :
    ∀ᶠ i in U, Represents (F.S.N i^i) (p.map (F.S.read i)) (q.map (F.S.read i))
      (F.S.read i d) (z.val i) := by
  obtain ⟨w,hw,hb⟩ := Scale.rational t
  have h₁ : (p.map F.S.value).eval (takeLimit (fun i => algebraMap ℚ Geo (w i))) =
      F.S.value d * liftInt (F.x z) := by
    rw [hw,hp,eval_mul,eval_C]
    change _ * eval (F.S.ground.subtype t) _ = _
    rw [eval_map_apply,hf]
    rfl
  have h₂ : (q.map F.S.value).eval (takeLimit (fun i => algebraMap ℚ Geo (w i))) =
      F.S.value d * liftInt (F.y z) := by
    rw [hw,hq,eval_mul,eval_C]
    change _ * eval (F.S.ground.subtype t) _ = _
    rw [eval_map_apply,hg]
    rfl
  filter_upwards [hb,Scale.read_evaluation h₁,Scale.read_evaluation h₂] with i hi he hh
  exact ⟨_,hi,he,hh⟩

theorem realize (hc : PlaneCount) (hs : ∀ i, Supported (F.E i) D) :
    ∀ᶠ i in U, Found (F.E i) i (F.S.N i^i) ((F.S.N i:ℝ)^(F.α/2)) := by
  classical
  obtain ⟨f,g,hg⟩ := F.chart hc hs
  obtain ⟨d,hd,p,q,hp,hq⟩ := F.S.clears.polynomial.two f g
  let P := C d * p
  let Q := C d * q
  let m := d*d
  have he (a : F.S.source[X]) (b : F.S.ground[X])
      (h : mapRingHom F.S.value a =
        mapRingHom F.S.value ((C.comp (RingHom.id F.S.source)) d) *
        mapRingHom F.S.ground.subtype b) :
      (C d * a).map F.S.value = C (F.S.value m) * b.map F.S.ground.subtype := by
    simp only [coe_mapRingHom,RingHom.comp_apply,RingHom.id_apply,map_C] at h
    rw [Polynomial.map_mul,map_C,h,← mul_assoc,← _root_.map_mul,← _root_.map_mul]
  let s (i : ℕ) := (F.E i).filter (Represents (F.S.N i^i) (P.map (F.S.read i))
    (Q.map (F.S.read i)) (F.S.read i m))
  have ht : ∀ᶠ z : F.Site in F.generic, ∀ᶠ i in U, z.val i ∈ s i := by
    filter_upwards [hg] with z hz
    obtain ⟨t,ha,hb⟩ := hz
    filter_upwards [z.property,F.rational_pair (he _ _ hp) (he _ _ hq) z t ha hb] with i hi hi'
    exact mem_filter.mpr ⟨hi,hi'⟩
  filter_upwards [F.transfer ht,Scale.coefficient_bounds P,Scale.coefficient_bounds Q,
    Scale.diagonal_bounds m,Scale.read_ne.mp hd,
    (eventually_ge_atTop P.natDegree).filter_mono Nat.hyperfilter_le_atTop,
    (eventually_ge_atTop Q.natDegree).filter_mono Nat.hyperfilter_le_atTop]
    with i hi hP hQ hm hn h₁ h₂
  refine ⟨_,_,_,?_,hm,natDegree_map_le.trans h₁,natDegree_map_le.trans h₂,hP,hQ,s i,
    filter_subset _ _,hi,fun z hz => (mem_filter.mp hz).2⟩
  rw [show m = d*d from rfl,_root_.map_mul,← sq]
  exact sq_pos_of_ne_zero hn

end Plane

/-- The compactness argument gives one choice of degree and height
exponent for all sufficiently large moduli. -/
theorem uniform (hc : PlaneCount) (D : ℕ) {α : ℝ} (ha : 0 < α) :
    ∃ C A N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H L : ℕ, 0 < H → 0 < L → H*L ≤ N →
      ∀ E ⊆ interval 0 H ×ˢ interval 0 L, Supported E D → (N:ℝ)^α ≤ E.card →
        Found E C (N^A) ((N:ℝ)^(α/2)) := by
  by_contra! h
  choose n hn H L hh hl hm E he hs hb hf using fun i => h i i (max i 2)
  let S : Scale := ⟨n,fun i => (le_max_right _ _).trans (hn i),
    fun i => (le_max_left _ _).trans (hn i)⟩
  let F : Plane := ⟨⟨S,E,α,ha,hb⟩,H,L,hh,hl,hm,he⟩
  obtain ⟨i,hi⟩ := (F.realize hc hs).exists
  exact hf i hi

end BoxMoments.Asymptotic
