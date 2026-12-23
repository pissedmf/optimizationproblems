module

public import BoxMoments.Smooth.Equation

/-!
# Independent integer lifts of every coefficient
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset BoxMoments.Asymptotic BoxMoments.Patch

namespace BoxMoments.Smooth

variable {d N D : ℕ}

theorem congruent (a b : Slot d → ℤ) (h : ∀ e, (a e : ZMod N) = b e) :
    MvPolynomial.map (Int.castRingHom (ZMod N)) (equation a) =
      MvPolynomial.map (Int.castRingHom (ZMod N)) (equation b) := by
  rw [equation,equation,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_monomial,Int.coe_castRingHom,h]

theorem substitute_eq (G P : Form)
    (h : MvPolynomial.map (Int.castRingHom (ZMod N)) G =
      MvPolynomial.map (Int.castRingHom (ZMod N)) P) (x y : ZMod N) :
    substitute x y G = substitute x y P := by
  unfold substitute
  simp only [coe_eval₂Hom,← eval_map,h]

theorem lift_sites {a : Slot d → ℤ} {G : Form} (hd : G.totalDegree ≤ d)
    (ha : ∀ e, (a e : ZMod N) = table d G e) (z : ℤ × ℤ)
    (hz : satisfies N G z ∧ smooth N G z) :
    satisfies N (equation a) z ∧ smooth N (equation a) z := by
  have hm {p : ℕ} (hp : p ∣ N) :
      MvPolynomial.map (Int.castRingHom (ZMod p)) (equation a) =
        MvPolynomial.map (Int.castRingHom (ZMod p)) G := by
    have he : ∀ e, (a e : ZMod p) = table d G e := by
      intro e
      simpa only [map_intCast] using congrArg (ZMod.castHom hp (ZMod p)) (ha e)
    exact (congruent _ _ he).trans (by rw [rebuild hd])
  refine ⟨(substitute_eq _ _ (hm (dvd_refl N)) _ _).trans hz.1,?_⟩
  intro p hp hn
  obtain ⟨j,hj⟩ := hz.2 p hp hn
  have he := congrArg (pderiv j) (hm hn)
  rw [pderiv_map,pderiv_map] at he
  exact ⟨j,by rw [substitute_eq _ _ he]; exact hj⟩

def lifts (N D : ℕ) (c : ℤ) : Finset ℤ :=
  (range (D+1)).image fun j : ℕ => (((c:ZMod N).val:ℤ) + j * (N:ℤ))

theorem lifts_card (hn : 0 < N) (c : ℤ) : (lifts N D c).card = D+1 := by
  rw [lifts,card_image_of_injective,card_range]
  intro i j h
  exact Nat.cast_injective (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (N:ℤ) ≠ 0)
    (add_left_cancel h))

theorem lifts_mem (hn : 0 < N) {a c : ℤ} (h : a ∈ lifts N D c) :
    (a : ZMod N) = c ∧ a.natAbs ≤ (D+1)*N := by
  have : NeZero N := ⟨hn.ne'⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  constructor
  · simp
  · have hu := (ZMod.val_lt (c:ZMod N)).le
    have hb := Nat.mul_le_mul_right N (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [Nat.add_mul,one_mul]
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast,add_comm]
    exact Nat.add_le_add hb hu

end BoxMoments.Smooth
