module

public import BoxMoments.Asymptotic.Support

/-!
# Returning the rational parameters to finite boxes

The exponent on the height bound is allowed to grow with the index in
a putative sequence of counterexamples. Each element of the ground
field meets this bound eventually, even if its own exponent depends on
the chosen sequence of sites.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset

namespace BoxMoments.Asymptotic

def Height (B : ℕ) (t : ℚ) :=
  ∃ a b : ℤ, b ≠ 0 ∧ a.natAbs ≤ B ∧ b.natAbs ≤ B ∧ t = (a:ℚ) / b

def Represents (B : ℕ) (P Q : ℤ[X]) (d : ℤ) (z : ℤ × ℤ) :=
  ∃ t : ℚ, Height B t ∧
    (P.map (Int.castRingHom ℚ)).eval t = (d:ℚ)*z.1 ∧
    (Q.map (Int.castRingHom ℚ)).eval t = (d:ℚ)*z.2

def SmallCoefficients (B : ℕ) (P : ℤ[X]) := ∀ j, (P.coeff j).natAbs ≤ B

namespace Scale

variable {S : Scale}

theorem diagonal_bounds (f : S.source) :
    ∀ᶠ i in U, (S.read i f).natAbs ≤ S.N i^i := by
  obtain ⟨a,ha⟩ := bounds f
  filter_upwards [ha,(eventually_ge_atTop a).filter_mono Nat.hyperfilter_le_atTop] with i hi hn
  exact hi.trans (Nat.pow_le_pow_right (Nat.lt_trans Nat.one_pos (S.large i)) hn)

theorem coefficient_bounds (f : S.source[X]) :
    ∀ᶠ i in U, SmallCoefficients (S.N i^i) (f.map (S.read i)) := by
  have he : ∀ᶠ i in U, ∀ n ∈ f.support, (S.read i (f.coeff n)).natAbs ≤ S.N i^i :=
    (eventually_all_finset _).mpr fun _ _ => diagonal_bounds _
  filter_upwards [he] with i hi
  intro j
  rw [coeff_map]
  by_cases h : j ∈ f.support
  · exact hi _ h
  rw [notMem_support_iff.mp h,map_zero,Int.natAbs_zero]
  exact Nat.zero_le _

theorem rational (z : S.ground) :
    ∃ t : ℕ → ℚ, takeLimit (fun i => algebraMap ℚ Geo (t i)) = z.val ∧
      ∀ᶠ i in U, Height (S.N i^i) (t i) := by
  obtain ⟨d,hd,hn,ha⟩ := z.property
  obtain ⟨a,he⟩ := Small.lift ha
  obtain ⟨b,hb⟩ := Small.lift hd
  refine ⟨fun i => (S.read i a : ℚ) / S.read i b,?_,?_⟩
  · have heq : (fun i => algebraMap ℚ Geo ((S.read i a : ℚ) / S.read i b)) =
        S.toGeo a / S.toGeo b := by
      funext i
      rw [_root_.map_div₀,map_intCast,map_intCast]
      rfl
    rw [heq]
    change S.value a / S.value b = _
    rw [he,hb,mul_div_cancel_left₀ _ hn]
  · filter_upwards [diagonal_bounds a,diagonal_bounds b,read_ne.mp (hb.symm ▸ hn)] with i hi hj hk
    exact ⟨_,_,hk,hi,hj,rfl⟩

theorem read_evaluation {f : S.source[X]} {d : S.source} {t : ℕ → ℚ} {x : ℕ → ℤ}
    (h : (f.map S.value).eval (takeLimit (fun i => algebraMap ℚ Geo (t i))) =
      S.value d * liftInt x) :
    ∀ᶠ i in U, ((f.map (S.read i)).map (Int.castRingHom ℚ)).eval (t i) =
      (S.read i d : ℚ) * x i := by
  let t' (i : ℕ) := algebraMap ℚ Geo (t i)
  have he : takeLimit ((f.map S.toGeo).eval t') =
      takeLimit (S.toGeo d * (fun i => (x i : Geo))) := by
    rw [← eval_map_apply,Polynomial.map_map,_root_.map_mul]
    exact h
  filter_upwards [limit_eq.mp he] with i hi
  apply (algebraMap ℚ Geo).injective
  rw [← eval_map_apply,Polynomial.map_map,Polynomial.map_map,_root_.map_mul,map_intCast,map_intCast]
  have hv := eval_map_apply (p := f.map S.toGeo) (atIndex i) t'
  rw [Polynomial.map_map] at hv
  have hm : ((algebraMap ℚ Geo).comp (Int.castRingHom ℚ)).comp (S.read i) =
      (atIndex i).comp S.toGeo := by ext1; simp
  rw [hm]
  exact hv.trans hi

end Scale

end BoxMoments.Asymptotic
