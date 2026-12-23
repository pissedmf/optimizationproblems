module

public import BoxMoments.Obstruction.Reciprocal
public import BoxMoments.Conflicts.Selection

/-!
# An actual diagonal collision

The three integer intervals can start immediately before the chosen
representatives. At every edge one signed sum has depth one and the
other has depth zero. The zero reading cancels at all edges.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Finset Pairing Triples Adelic Conflicts

structure Site (q p r s : ℕ) (a : Parameters) where
  x : Point
  c : Index → ZMod q
  first : Entry q p r s a.1 (x 0) (c 0)
  second : Entry q r s p a.2.1 (x 1) (c 1)
  third : Entry q s p r a.2.2 (x 2) (c 2)

variable {q P p r s : ℕ} [NeZero q] {a : Parameters}

theorem site (h : Primes P p r s) (hq : q = p^5*r^5*s^5) (ha : a ∈ choices P) :
    Nonempty (Site q p r s a) := by
  obtain ⟨hu,hv⟩ := mem_product.mp ha
  obtain ⟨hv,hw⟩ := mem_product.mp hv
  obtain ⟨x,c,hx⟩ := entry h hq hu
  obtain ⟨y,d,hy⟩ := entry h.turn (hq.trans (by ring)) hv
  obtain ⟨z,e,hz⟩ := entry h.turn.turn (hq.trans (by ring)) hw
  exact ⟨⟨![x,y,z],![c,d,e],hx,hy,hz⟩⟩

namespace Site

variable (S : Site q p r s a)

def lists (H : ℕ) (i : Index) := units q (S.x i - 1) H

omit [NeZero q] in
theorem units (i : Index) : IsUnit (S.x i:ZMod q) := by
  fin_cases i
  · exact S.first.unit
  · exact S.second.unit
  exact S.third.unit

omit [NeZero q] in
theorem diagonal {H : ℕ} (hh : 0 < H) :
    (S.x,S.x) ∈ equalPairs (box (S.lists H)) (part S.c univ) := by
  have hx : S.x ∈ box (S.lists H) := by
    apply mem_box.mpr
    intro i
    exact mem_units.mpr ⟨mem_interval.mpr (by omega),S.units i⟩
  exact mem_equalPairs.mpr ⟨⟨hx,hx⟩,rfl⟩

def signedAt (p : ℕ) (v : Bool) (z : ZMod (p^5)) := if v then -z else z

def phase (p : ℕ) (u v : Bool) :=
  signedAt p u 1 + signedAt p v (p-1)

theorem reduce_phase {i : Index} {t : ℕ} {y : ZMod t}
    (hd : t ∣ q) (he : red t (reciprocal (S.c i) (S.x i)) = y) (v : Reading) :
    red t (reciprocal (RationalData.signed (sign v) S.c i) (S.x i)) =
      if sign v i then -y else y := by
  rw [signed_value]
  split
  · rw [red_eq hd,map_neg,← red_eq hd,he]
  exact he

theorem reduce_sum (v : Reading) (hd : p^5 ∣ q) :
    red (p^5) (Triples.read S.c (S.x,S.x) v) = phase p (sign v 0) (sign v 1) := by
  have he : (Triples.exchange v (S.x,S.x)).1 = S.x := by funext i; simp [Triples.exchange]
  have hu := red_input hd S.first.unit
  have h₁ : red (p^5) (reciprocal (S.c 0) (S.x 0)) = 1 := by
    rw [red_reciprocal hd _ S.first.unit,reciprocal,S.first.cp,← S.first.xp,
      ZMod.mul_inv_of_unit _ hu]
  have h₂ : red (p^5) (reciprocal (S.c 1) (S.x 1)) = (p:ZMod (p^5))-1 := by
    rw [red_reciprocal hd _ S.second.unit,reciprocal,S.second.cs,S.second.xs,show (1:ZMod (p^5))⁻¹ = 1 by
      simpa only [mul_one] using ZMod.inv_mul_of_unit (1:ZMod (p^5)) isUnit_one,mul_one]
  have h₃ : red (p^5) (reciprocal (S.c 2) (S.x 2)) = 0 := by
    rw [red_reciprocal hd _ S.third.unit,reciprocal,S.third.cr,zero_mul]
  have h₁' := S.reduce_phase hd h₁ v
  have h₂' := S.reduce_phase hd h₂ v
  have h₃' := S.reduce_phase hd h₃ v
  rw [Triples.read,he,Adelic.part,Fin.sum_univ_three]
  simp only [red_eq hd,map_add] at h₁' h₂' h₃' ⊢
  simp only [h₁',h₂',h₃',neg_zero,ite_self,add_zero,phase,signedAt]

end Site

end BoxMoments.Obstruction
