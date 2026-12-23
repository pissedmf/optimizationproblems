module

public import BoxMoments.Triangles.Bound

/-!
# Converting exact mixed terms to central frames and leading divisors
-/

@[expose] public section

namespace BoxMoments.Periods

variable {m n k p j t X Y Z G : ℕ} {e : Edge m} {T : Triangle}

structure Edge.Mixed (e : Edge m) (p t : ℕ) : Prop where
  prime : p.Prime
  odd : p ≠ 2
  factor : ∃ u : ℤ, e.C = (t:ℤ)*u ∧ IsUnit (u:ZMod p)

theorem Edge.Mixed.reverse (h : e.Mixed p t) : e.swap.Mixed p t :=
  ⟨h.prime,h.odd,h.factor⟩

theorem Edge.Mixed.price (h : e.Mixed p t) (hm : m = t*k)
    (ht : 0 < t) (hk : k ∣ p^j) : e.Price k := by
  obtain ⟨u,he,hu⟩ := h.factor
  apply Edge.exact_mixed hm ht he
  rw [Pairing.unit_iff] at hu ⊢
  exact (hu.pow_right _).of_dvd_right hk

theorem Edge.Mixed.square (h : e.Mixed p (p^2)) (hm : m = p^3) :
    e.Price (p^2) := by
  have hp := h.prime.pos
  have he : m = p^2*p := by rw [hm,pow_succ]
  obtain ⟨u,hu,_⟩ := h.factor
  exact Edge.improved h.prime (he ▸ dvd_mul_right _ _)
    ⟨u,hu⟩ (h.price he (by positivity) (dvd_pow_self p (by decide : (1:ℕ) ≠ 0)))

theorem Triangle.centered (h : T.center.Mixed p t)
    (he : T.M = t*p) (hl : p ∣ t) (hu : t ∣ p^2)
    (hv : X*Y*Z^2*G^4 ≤ t*T.L*T.R) : T.Centered X Y Z G := by
  obtain ⟨M,L,R,hm,hL,hR,hml,hmr,hlr,e,f,g⟩ := T
  change M = t*p at he
  subst M
  change e.Mixed p t at h
  obtain ⟨c,hc,hunit⟩ := h.factor
  have ht := Nat.pos_of_dvd_of_pos (dvd_mul_right t p) hm
  have ha := all_units (m := t) (a := e.A) fun r hr hd =>
    (e.regular r hr (hd.trans (dvd_mul_right _ _))).1
  have hb := all_units (m := t) (a := e.B) fun r hr hd =>
    (e.regular r hr (hd.trans (dvd_mul_right _ _))).2.1
  let S : Frame := ⟨t,p,L,R,e.A,e.B,ht,h.prime.pos,hL,hR,hml,hmr,hlr,ha,hb,
    Nat.le_of_dvd (pow_pos h.prime.pos 2) hu⟩
  let J : S.System := ⟨h.prime,h.odd,hl,hu,c,hunit,f,g⟩
  refine ⟨S,J,?_,hv⟩
  have he : J.core = e := by
    obtain ⟨a,b,c',hs⟩ := e
    change c' = (t:ℤ)*c at hc
    subst c'
    rfl
  change Triangle.mk (t*p) L R _ _ _ _ _ _ J.core f g = _
  rw [he]

theorem Triangle.short_of_area (h : 0 < G) (hv : (X*Y*Z*G^4)^2 ≤ T.N) :
    T.Short X Y Z G := by
  by_contra hh
  unfold Short at hh
  push Not at hh
  obtain ⟨h₁,h₂,h₃⟩ := hh
  have ht := Nat.mul_lt_mul_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le h₁ h₃.le (T.hl.trans h₃)) h₂.le (T.hr.trans h₂)
  apply ht.not_ge
  calc
    _ = (X*Y*Z*G^3)^2 := by ring
    _ ≤ (X*Y*Z*G^4)^2 := by gcongr; omega
    _ ≤ _ := hv

end BoxMoments.Periods
