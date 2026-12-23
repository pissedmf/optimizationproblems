module

public import BoxMoments.Triangles.Mixed

/-!
# A fourth-power cancellation, with cubes or fourth powers on the other edges

The cancelled edge is 12 at p. The other two edges are 13 at s
and 23 at r. Their reduced moduli are s times u and r times v.
-/

@[expose] public section

namespace BoxMoments.Periods.Triangle

open Patch Filter

variable {T : Triangle} {p r s u v X Y Z G k : ℕ} {E : Points} {α : ℝ}

structure Fourth (T : Triangle) (p r s u v : ℕ) : Prop where
  M : T.M = p^3
  L : T.L = s*u
  R : T.R = r*v
  center : T.center.Mixed p (p^2)
  left : T.left.Mixed s s
  right : T.right.Mixed r r
  lenL : u = s ∨ u = s^2
  lenR : v = r ∨ v = r^2

namespace Fourth

variable (h : T.Fourth p r s u v)

theorem prices (h : T.Fourth p r s u v) : T.Prices (p^2) u v := by
  have hp := h.center.prime.pos
  have hs := h.left.prime.pos
  have hr := h.right.prime.pos
  have hu : u ∣ s^2 := h.lenL.elim (fun he => he ▸ dvd_pow_self s (by decide : (2:ℕ) ≠ 0))
    (fun he => dvd_of_eq he)
  have hv : v ∣ r^2 := h.lenR.elim (fun he => he ▸ dvd_pow_self r (by decide : (2:ℕ) ≠ 0))
    (fun he => dvd_of_eq he)
  exact ⟨by positivity,Nat.pos_of_dvd_of_pos hu (by positivity),
    Nat.pos_of_dvd_of_pos hv (by positivity),by rw [h.M]; exact pow_dvd_pow _ (by decide),
    by rw [h.L]; exact dvd_mul_left _ _,by rw [h.R]; exact dvd_mul_left _ _,
    h.center.square h.M,h.left.price h.L hs hu,h.right.price h.R hr hv⟩

def Chosen (p r s u v X Y Z : ℕ) :=
  Z ≤ r*s ∨ (v = r ∧ X ≤ p*s) ∨ (u = s ∧ Y ≤ p*r)

theorem applicable (h : T.Fourth p r s u v) (hc : Chosen p r s u v X Y Z)
    (hv : X*Y*Z*G^4 ≤ p^2*u*v) : T.Applicable X Y Z G := by
  rcases hc with hz|⟨he,hx⟩|⟨he,hy⟩
  · refine Or.inr (Or.inl (centered h.center (by rw [h.M,pow_succ])
      (dvd_pow_self _ (by decide)) (dvd_refl _) ?_))
    rw [h.L,h.R]
    convert! Nat.mul_le_mul hv hz using 1 <;> ring
  · subst v
    right
    right
    left
    apply centered (T := T.rotate) h.right (by exact h.R) (dvd_refl _) (dvd_pow_self _ (by decide))
    change Y*Z*X^2*G^4 ≤ r*T.M*T.L
    rw [h.M,h.L]
    convert! Nat.mul_le_mul hv hx using 1 <;> ring
  subst u
  right
  right
  right
  apply centered (T := T.rotate.rotate) h.left.reverse (by exact h.L)
    (dvd_refl _) (dvd_pow_self _ (by decide))
  change Z*X*Y^2*G^4 ≤ s*T.R*T.M
  rw [h.M,h.R]
  convert! Nat.mul_le_mul hv hy using 1 <;> ring

theorem few (h : T.Fourth p r s u v) (hb : Bound G k α) (hn : T.N ≤ G^k)
    (hs : T.Sites E X Y Z) (hc : Chosen p r s u v X Y Z)
    (hv : X*Y*Z*G^4 ≤ p^2*u*v) : (E.card:ℝ) < (G:ℝ)^α :=
  hb hn hs ⟨_,_,_,h.prices,hv⟩ (h.applicable hc hv)

end Fourth

end BoxMoments.Periods.Triangle
