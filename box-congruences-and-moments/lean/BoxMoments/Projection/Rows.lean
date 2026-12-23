module

public import BoxMoments.Obstruction.Period

/-!
# Integral quotient coordinates in dimension three

The vectors are rows unless they occur as columns of the inverse.
Two ordinary Bézout identities give a primitive direction, its
content and a dual basis, including the three coordinate axes.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods

def dot (a b : Triple) := one a * one b + two a * two b + three a * three b

def cross (a b : Triple) : Triple :=
  (two a * three b - three a * two b, three a * one b - one a * three b,
    one a * two b - two a * one b)

def scale (g : ℕ) (v : Triple) : Triple := (one v * g,two v * g,three v * g)

structure Basis (v : Triple) where
  a : Triple
  b : Triple
  t : Triple
  normal : cross a b = v
  unit : dot t v = 1

theorem pair (a b : ℤ) :
    ∃ (u v : ℤ) (k : ℕ), IsCoprime u v ∧ a = u*k ∧ b = v*k := by
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨1,0,0,⟨1,0,by norm_num⟩,by simp [h.1],by simp [h.2]⟩
  let k := Nat.gcd a.natAbs b.natAbs
  have hk : 0 < k := by
    by_cases ha : a = 0
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (fun hb => h ⟨ha,hb⟩))
    exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
  have hl : (k:ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hr : (k:ℤ) ∣ b := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  refine ⟨a/k,b/k,k,?_,(Int.ediv_mul_cancel hl).symm,(Int.ediv_mul_cancel hr).symm⟩
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_ediv_of_dvd hl,Int.natAbs_ediv_of_dvd hr,
    Int.natAbs_natCast]
  exact Nat.coprime_div_gcd_div_gcd hk

theorem complete {w : Triple} (hw : w ≠ 0) :
    ∃ (v : Triple) (g : ℕ), 0 < g ∧ w = scale g v ∧ Nonempty (Basis v) := by
  obtain ⟨a,b,d,⟨u,z,h⟩,ha,hb⟩ := pair (one w) (two w)
  obtain ⟨x,y,g,⟨s,t,h'⟩,hx,hy⟩ := pair d (three w)
  let v : Triple := (a*x,b*x,y)
  have he : w = scale g v := by
    simp only [scale,v,one,two,three] at *
    exact Prod.ext (by simp [ha,hx,mul_assoc]) (Prod.ext (by simp [hb,hx,mul_assoc]) hy)
  refine ⟨v,g,Nat.pos_of_ne_zero (fun hg => hw ?_),he,
    ⟨⟨(b,-a,0),(u*y,z*y,-x),(s*u,s*z,t),?_,?_⟩⟩⟩
  · rw [he,hg]
    simp [scale]
  · simp only [cross,v,one,two,three,Prod.mk.injEq]
    exact ⟨by ring,by ring,by linear_combination y*h⟩
  simp only [dot,v,one,two,three]
  linear_combination s*x*h + h'

namespace Basis

variable {v : Triple} (D : Basis v)

def project (x : Triple) : ℤ × ℤ := (dot D.a x,dot D.b x)
def left := cross D.b D.t
def right := cross D.t D.a

include D in
theorem nz : v ≠ 0 := by
  intro h
  have he := D.unit
  rw [congrArg (dot D.t) h] at he
  simp [dot,one,two,three] at he

theorem determinant : dot D.t (cross D.a D.b) = 1 := D.normal.symm ▸ D.unit

theorem inverse (x : Triple) :
    ∀ i ∈ ({one,two,three} : Set (Triple → ℤ)),
      i D.left * (D.project x).1 + i D.right * (D.project x).2 + i v * dot D.t x = i x := by
  intro i hi
  have h := D.determinant
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rw [← congrArg i D.normal]
  rcases hi with rfl | rfl | rfl <;>
    simp only [project,left,right,cross,dot,one,two,three] at *
  · linear_combination x.1*h
  · linear_combination x.2.1*h
  linear_combination x.2.2*h

end Basis

end BoxMoments.Projection
