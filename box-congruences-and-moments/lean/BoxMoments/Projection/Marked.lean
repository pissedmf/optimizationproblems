module

public import BoxMoments.Projection.Extraction
public import BoxMoments.Reductions.Frequencies

/-!
# The index saving after one marked digit at each fifth power

The three mixed coefficients are each divisible by the square of
the corresponding prime, even when a target has depth two.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods Reductions

def orient (T : Triangle) : System :=
  ⟨T.M,T.R,T.L,T.hm,T.hr,T.hl,T.mr,T.ml,T.lr.symm,T.center,T.right,T.left.swap⟩

theorem orient_on {T : Triangle} {E : Points} (h : T.On E) :
    (orient T).On E :=
  ⟨fun _ hx => (h _ hx).1,fun _ hx => (h _ hx).2.2,
    fun _ hx => (T.left.swap_iff _ _).mpr (h _ hx).2.1⟩

theorem index_edge {p P M D H : ℕ} {a : Link p P M} {x y t : ℤ}
    (h : a.Base D H t x y) (hm : M = P^4) (ht : (P:ℤ) ∣ t) :
    rest M h.edge.C ≤ P^2 := by
  apply Nat.le_of_dvd (pow_pos a.positive _)
  apply (rest_iff a.modulus).mpr
  obtain ⟨z,hz⟩ := ht
  refine ⟨-(z*D*H),?_⟩
  simp only [Link.Base.edge,hm,hz,Nat.cast_pow]
  ring

structure Marked (g : Grid) (t : Triple) : Prop where
  m : g.M = g.P^4
  l : g.L = g.S^4
  n : g.N = g.R^4
  p : (g.P:ℤ) ∣ one t
  s : (g.S:ℤ) ∣ two t
  r : (g.R:ℤ) ∣ three t

def base (g : Grid) := g.P*g.S*g.R

namespace Marked

variable {g : Grid} {x t : Triple} {S : Size} {G : ℕ} (hm : Marked g t) (h : g.At t x)

include hm

theorem index : (orient h.triangle).K ≤ (base g)^2 := by
  have h₁ := index_edge h.coreBase hm.m hm.p
  have h₂ := index_edge h.leftBase hm.l hm.s
  have h₃ := index_edge h.rightBase hm.n hm.r
  exact (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₃) h₂).trans (le_of_eq (by unfold base; ring))

theorem modulus : (orient h.triangle).N = (base g)^4 := by
  change g.M*g.N*g.L = _
  rw [hm.m,hm.n,hm.l]
  unfold base
  ring

theorem bound (hv : S.volume^2*(6*G)^3 ≤ (base g)^6) :
    (orient h.triangle).K*S.volume^2*(6*G)^3 ≤ (orient h.triangle).N^2 := by
  rw [mul_assoc,hm.modulus]
  exact (Nat.mul_le_mul (hm.index h) hv).trans (le_of_eq (by ring))

theorem reduced (hg : 3 ≤ G) (hv : S.volume*G^4 ≤ (base g)^3) :
    (orient h.triangle).K*S.volume^2*(6*G)^3 ≤ (orient h.triangle).N^2 := by
  apply hm.bound
  have hh : (6*G)^3 ≤ (G^4)^2 := by
    have hu := Nat.pow_le_pow_left hg 5
    calc
      _ = 216*G^3 := by ring
      _ ≤ G^5*G^3 := Nat.mul_le_mul_right _ (by norm_num at hu; omega)
      _ = _ := by ring
  exact (Nat.mul_le_mul_left _ hh).trans (by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left hv 2).trans (le_of_eq (by ring)))

end Marked

end BoxMoments.Projection
