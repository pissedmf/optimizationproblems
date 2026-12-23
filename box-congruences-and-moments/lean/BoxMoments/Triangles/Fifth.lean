module

public import BoxMoments.Triangles.Mixed

/-!
# Two deeper cancellations at fifth powers

After reduction the first edge is linear and the edge at r
has mixed term of exact order two. In the wide case this last
edge is the centre of the projection.
-/

@[expose] public section

namespace BoxMoments.Periods.Triangle

variable {T : Triangle} {p r s X Y Z G k : ℕ} {E : Points} {α : ℝ}

structure Fifth (T : Triangle) (p r : ℕ) : Prop where
  prime : p.Prime
  smaller : p < r
  M : T.M = p^3
  R : T.R = r^3
  right : T.right.Mixed r (r^2)

namespace Fifth

theorem early_barrier (h : T.Fifth p r) (hs : T.left.Mixed s s) (hl : T.L = s^4)
    (hv : X*Y*Z*G^4 ≤ p*r*s^3) : T.Barrier X Y Z G := by
  have hp := h.prime.pos
  have hr := h.right.prime.pos
  have ht := hs.prime.pos
  refine ⟨1,s^3,r^2,⟨by decide,by positivity,by positivity,one_dvd _,
    by rw [hl]; exact pow_dvd_pow _ (by decide),by rw [h.R]; exact pow_dvd_pow _ (by decide),
    Edge.one_price _,hs.price (by rw [hl,pow_succ']) ht (dvd_refl _),h.right.square h.R⟩,?_⟩
  apply hv.trans
  exact (Nat.mul_le_mul_right (s^3) (Nat.mul_le_mul_right r h.smaller.le)).trans_eq (by ring)

theorem late_barrier (h : T.Fifth p r) (hs : T.left.Mixed s (s^2)) (hl : T.L = s^3)
    (hv : X*Y*Z*G^4 ≤ p*r*s) : T.Barrier X Y Z G := by
  have hp := h.prime.pos
  have hr := h.right.prime.pos
  have ht := hs.prime.pos
  refine ⟨1,s^2,r^2,⟨by decide,by positivity,by positivity,one_dvd _,
    by rw [hl]; exact pow_dvd_pow _ (by decide),by rw [h.R]; exact pow_dvd_pow _ (by decide),
    Edge.one_price _,hs.square hl,h.right.square h.R⟩,?_⟩
  apply hv.trans
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right r h.smaller.le)
    (show s ≤ s^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ ht)).trans_eq (by ring)

theorem wide_area (hp : 0 < p) (hpr : p < r) (hs : 0 < s) (hy : 0 < Y) (hg : 0 < G)
    (hl : s^4 ≤ Z*X*G^2) (hr : r^3 ≤ Y*Z*G^2)
    (hv : X*Y*Z*G^4 ≤ p*r*s^3) : Y*Z*X^2*G^4 ≤ r^2*p^3*s^4 := by
  have hs' : s ≤ p*r := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hs 3)
    calc
      _ = s^4 := by ring
      _ ≤ Z*X*G^2 := hl
      _ ≤ Z*X*G^2*(Y*G^2) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = X*Y*Z*G^4 := by ring
      _ ≤ _ := hv
  have hu : s^2 ≤ p*r^3 := by
    calc
      _ ≤ (p*r)^2 := Nat.pow_le_pow_left hs' 2
      _ = p*(p*r^2) := by ring
      _ ≤ p*(r*r^2) := by gcongr
      _ = _ := by ring
  have hr' : 0 < r := by omega
  have hx : X ≤ p^2*r*s := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hr' 3)
    calc
      _ ≤ X*(Y*Z*G^2) := by gcongr
      _ ≤ X*(Y*Z*G^2)*G^2 := Nat.le_mul_of_pos_right _ (pow_pos hg _)
      _ = X*Y*Z*G^4 := by ring
      _ ≤ p*r*s^3 := hv
      _ = p*r*s*s^2 := by ring
      _ ≤ p*r*s*(p*r^3) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  convert! Nat.mul_le_mul hv hx using 1 <;> ring

theorem shallow (h : T.Fifth p r) (hs : T.left.Mixed s s) (hl : T.L = s^4)
    (hb : Bound G k α) (hn : T.N ≤ G^k) (he : T.Sites E X Y Z) (hg : 0 < G)
    (hv : X*Y*Z*G^4 ≤ p*r*s^3) : (E.card:ℝ) < (G:ℝ)^α := by
  refine hb hn he (h.early_barrier hs hl hv) ?_
  by_cases hh : T.Short X Y Z G
  · exact Or.inl hh
  have hu : T.L ≤ Z*X*G^2 := le_of_not_ge fun hh' => hh (Or.inr (Or.inr hh'))
  have ht : T.R ≤ Y*Z*G^2 := le_of_not_ge fun hh' => hh (Or.inr (Or.inl hh'))
  rw [hl] at hu
  rw [h.R] at ht
  refine Or.inr (Or.inr (Or.inl (centered (T := T.rotate) h.right
    (h.R.trans (pow_succ _ _)) (dvd_pow_self _ (by decide)) (dvd_refl _) ?_)))
  change Y*Z*X^2*G^4 ≤ r^2*T.M*T.L
  rw [h.M,hl]
  exact wide_area h.prime.pos h.smaller hs.prime.pos he.y hg hu ht hv

theorem deep (h : T.Fifth p r) (hs : T.left.Mixed s (s^2)) (hl : T.L = s^3)
    (hb : Bound G k α) (hn : T.N ≤ G^k) (he : T.Sites E X Y Z) (hg : 0 < G)
    (hv : X*Y*Z*G^4 ≤ p*r*s) : (E.card:ℝ) < (G:ℝ)^α := by
  refine hb hn he (h.late_barrier hs hl hv) (Or.inl (short_of_area hg ?_))
  rw [N,h.M,h.R,hl]
  have hp := h.prime.pos
  have hr := h.right.prime.pos
  have hu := hs.prime.pos
  calc
    _ ≤ (p*r*s)^2 := Nat.pow_le_pow_left hv _
    _ ≤ (p*r*s)^3 := Nat.pow_le_pow_right (by positivity) (by decide)
    _ = _ := by ring

end Fifth

end BoxMoments.Periods.Triangle
