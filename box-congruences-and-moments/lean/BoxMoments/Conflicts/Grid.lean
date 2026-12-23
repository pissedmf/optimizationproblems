module

public import BoxMoments.Conflicts.Digits

/-!
# The three-link system determined by conductor orders
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Conflicts

open Finset Triples Adelic Cycles Reductions

structure Mark (a : ℕ) where
  val : ℕ
  pos : 0 < val
  half : 2*val ≤ a

theorem Mark.residual {a : ℕ} (h : Mark a) : 0 < a - h.val := by
  have := h.pos
  have := h.half
  omega

theorem Mark.divides {a : ℕ} (h : Mark a) (p : ℕ) : p^h.val ∣ p^(a-h.val) :=
  pow_dvd_pow _ (by have := h.half; omega)

variable {q p a : ℕ} [NeZero q] {D : Layout} {c : Index → ZMod q}

namespace Edge

variable (e : Edge D c p a) (ho : p ≠ 2) (h : Mark a)

def link : Link p (p^h.val) (p^(a-h.val)) where
  c := (c D.i).val
  f := (c D.j).val
  prime := e.prime
  odd := ho
  left := digit_unit e.prime e.pos e.total e.i
  right := digit_unit e.prime e.pos e.total e.j
  mark := dvd_pow_self _ h.pos.ne'
  remaining := dvd_pow_self _ h.residual.ne'
  only _ hl hd := (Nat.prime_dvd_prime_iff_eq hl e.prime).mp (hl.dvd_of_dvd_pow hd)
  positive := pow_pos e.prime.pos _
  modulus := pow_pos e.prime.pos _

theorem link_fits : (e.link ho h).Fits (c D.i) (c D.j) (c D.k) := by
  have he : p^h.val*p^(a-h.val) = p^a := by
    rw [← pow_add,Nat.add_sub_of_le (by have := h.half; omega)]
  refine ⟨?_,rfl,rfl,?_⟩
  · rw [he]
    exact (e.prime.pow_dvd_iff_le_factorization (NeZero.ne q)).mpr e.total.ge
  rw [he]
  exact vanish e.prime e.total (by rw [show exponent p (c D.k) = 0 from e.k,Nat.sub_zero])

end Edge

namespace Powers

variable {N : Powers} (h : N.Orders D (indices c)) (he : q = N.Q) (ho : N.Odd)
  (u : Mark N.a) (v : Mark N.b) (w : Mark N.d)

def Orders.grid : Grid where
  p := N.p
  s := N.s
  r := N.r
  P := N.p^u.val
  S := N.s^v.val
  R := N.r^w.val
  M := N.p^(N.a-u.val)
  L := N.s^(N.b-v.val)
  N := N.r^(N.d-w.val)
  core := (h.edge he).link ho.1 u
  left := (h.left he).link ho.2.1 v
  right := (h.right he).link ho.2.2 w
  ps := (N.copPS.pow_left _).pow_right _
  pr := (N.copPR.pow_left _).pow_right _
  sr := (N.copSR.pow_left _).pow_right _
  ml := (N.copPS.pow_left _).pow_right _
  mn := (N.copPR.pow_left _).pow_right _
  ln := (N.copSR.pow_left _).pow_right _

theorem Orders.live : D.Live (h.grid he ho u v w) c :=
  ⟨⟨(h.edge he).link_fits ho.1 u,(h.left he).link_fits ho.2.1 v,
    (h.right he).link_fits ho.2.2 w⟩,u.divides _,w.divides _,v.divides _⟩

theorem Orders.size : (h.grid he ho u v w).size ≤ q := by
  change N.p^(N.a-u.val)*N.s^(N.b-v.val)*N.r^(N.d-w.val) ≤ q
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right N.hp.pos (Nat.sub_le _ _))
    (Nat.pow_le_pow_right N.hs.pos (Nat.sub_le _ _))) (Nat.pow_le_pow_right N.hr.pos (Nat.sub_le _ _))

end Powers

end BoxMoments.Conflicts
