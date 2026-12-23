module

public import BoxMoments.CubeRatios.Membership

/-!
# The central linear equation recovers the squared input ratio
-/

@[expose] public section

noncomputable section

namespace BoxMoments.CubeRatios

open Periods Periods.Triangle Patch

variable {T : Triangle} {E : Points} {p r s G d X Y Z m : ℕ}
    {a b z : ZMod (p^2)} {c f t x y : ℤ}

structure Direction (e : Edge m) (a b z : ZMod (p^2)) : Prop where
  factor : IsUnit a
  unit : IsUnit z
  first : (e.A:ZMod (p^2)) = -(a*z)
  second : (e.B:ZMod (p^2))*z = b

theorem direction {e : Edge m} {L R : ℤ} (h : EqualAt (p^2) c f t x y)
    (hx : IsUnit (x:ZMod (p^2))) (hy : IsUnit (y:ZMod (p^2)))
    (hc : IsUnit (c:ZMod (p^2))) (hl : IsUnit (L:ZMod (p^2)))
    (h₁ : e.A = (f-t*y)*L) (h₂ : e.B = (c-t*x)*R) :
    Direction (p := p) e ((c:ZMod (p^2))*(L:ZMod (p^2))) (-((f:ZMod (p^2))*(R:ZMod (p^2)))) (tag p x y) := by
  refine ⟨hc.mul hl,tag_unit hx hy,?_,?_⟩
  · rw [h₁,Int.cast_mul,Int.cast_sub,Int.cast_mul]
    linear_combination (L:ZMod (p^2)) * h.tag_eq hx
  rw [h₂,Int.cast_mul,Int.cast_sub,Int.cast_mul]
  linear_combination (R:ZMod (p^2)) * h.tag_eq hx - (t:ZMod (p^2))*R * tag_mul hx y

theorem law (U : Record T E d p r s X Y Z) (h : T.Cubes p r s)
    (hd : Direction T.center a b z) :
    Law a b z U.V.X.leadingCoeff U.V.Y.leadingCoeff := by
  have hu := (h.prime.coprime_iff_not_dvd.mpr (U.clean h).1).symm.pow_right 2
  refine ⟨hd.factor,hd.unit,(Pairing.unit_iff _ _).mpr hu,?_⟩
  have he := Edge.linear_digit U.V.center (dvd_of_eq h.M.symm) h.flat U.V.X.natDegree
  rw [← Polynomial.leadingCoeff,U.equal_degree h,← Polynomial.leadingCoeff] at he
  have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,hd.first] at hf
  linear_combination -z * hf + (U.V.Y.leadingCoeff:ZMod (p^2))*hd.second

variable [NeZero p]

theorem off_list {k : ℕ} {α : ℝ} (he : CubeExtraction G k d α)
    (h : T.Cubes p r s) (hn : T.N ≤ G^k) (hs : T.Sites E X Y Z)
    (hg : 3*(d+1) ≤ G) (hv : X*Y*Z*G^4 ≤ p*r*s)
    (hd : Direction T.center a b z)
    (hz : z ∉ tags G d X Y Z a b (read s T.left) (read r T.right)) :
    (E.card:ℝ) < (G:ℝ)^α := by
  by_contra! hc
  obtain ⟨U⟩ := he h hn hs hv hc
  exact hz (listed U h hg hv (law U h hd))

end BoxMoments.CubeRatios
