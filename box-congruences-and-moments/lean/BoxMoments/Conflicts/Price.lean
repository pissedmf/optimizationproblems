module

public import BoxMoments.Conflicts.Selection

/-!
# The only costly case for cubes and fourth powers
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Conflicts

open Finset Triples Adelic Cycles

variable {q : ℕ} [NeZero q] {D : Layout} {N : Powers} {c : Index → ZMod q}
  {e : Copies} {s : Index → Finset ℤ}

def Costly (c : Index → ZMod q) (e : Copies) :=
  ∀ t, 2 < price q.primeFactors (levels c) (columns c e) t

omit [NeZero q] in
theorem single_price (hm : N.Orders D (indices c)) (hq : q = N.Q)
    {t : Reading} (hl : columns c e N.s t = N.b) (hr : columns c e N.r t = N.d) :
    price q.primeFactors (levels c) (columns c e) t =
      N.p ^ deficit (levels c N.p) (columns c e N.p t) := by
  have he : q.primeFactors = {N.p,N.s,N.r} := congrArg Nat.primeFactors hq |>.trans N.factors
  rw [price,he,prod_insert (by simp [N.ps,N.pr]),prod_insert (by simp [N.sr]),
    prod_singleton,(hm.left hq).cost,(hm.right hq).cost,hl,hr]
  simp

omit [NeZero q] in
theorem Costly.conflict (hc : Costly c e) (hm : N.Orders D (indices c))
    (hq : q = N.Q) : Conflict N c e := by
  rintro t ⟨hp,hs,hr⟩
  have hu := hc t
  rw [single_price hm hq hs hr,(hm.edge hq).cost,hp] at hu
  simp at hu

theorem Collision.center (h : Collision s c e) (hc : Costly c e)
    (hm : N.Orders D (indices c)) (hq : q = N.Q) (ha : N.a ≤ 4)
    (hs : N.s ≠ 2) (hr : N.r ≠ 2) :
    N.p ≠ 2 ∧ HasDepth c e N.p N.a 1 := by
  obtain ⟨t,hl,hr'⟩ := h.select hm hq hs hr
  have hu := hc t
  rw [single_price hm hq hl hr'] at hu
  have hp := hm.edge hq
  have hd : 0 < deficit (levels c N.p) (columns c e N.p t) := by
    by_contra! hv
    rw [Nat.eq_zero_of_le_zero hv,pow_zero] at hu
    omega
  have he : deficit (levels c N.p) (columns c e N.p t) = 1 :=
    Nat.le_antisymm (hp.at_most_one ha _) hd
  rw [he,pow_one] at hu
  exact ⟨hu.ne',t,hp.one ha hd⟩

theorem Collision.costly (h : Collision s c e) (hc : Costly c e)
    (hm : N.Orders D (indices c)) (hq : q = N.Q) (ha : N.a ≤ 4) (hb : N.b ≤ 4) (hd : N.d ≤ 4) :
    N.Odd ∧ ∃ t, Selected N D c e 1 1 1 t := by
  have h₁ := h.center hc hm hq ha
  have h₂ : N.r ≠ 2 → N.p ≠ 2 → N.s ≠ 2 ∧ HasDepth c e N.s N.b 1 :=
    h.center hc hm.turn.turn (hq.trans (N.turn.turn_Q.trans N.turn_Q).symm) hb
  have h₃ : N.p ≠ 2 → N.s ≠ 2 → N.r ≠ 2 ∧ HasDepth c e N.r N.d 1 :=
    h.center hc hm.turn (hq.trans N.turn_Q.symm) hd
  have hp : N.p ≠ 2 := by
    intro hh
    exact (h₁ (fun he => N.ps (hh.trans he.symm)) (fun he => N.pr (hh.trans he.symm))).1 hh
  have hs : N.s ≠ 2 := by
    intro hh
    exact (h₂ (fun he => N.sr (hh.trans he.symm)) hp).1 hh
  obtain ⟨hr,hdr⟩ := h₃ hp hs
  have ho : N.Odd := ⟨hp,hs,hr⟩
  exact ⟨ho,h.forced hm hq ho (hc.conflict hm hq) (by decide) (by decide) (by decide)
    (h₁ hs hr).2 (h₂ hr hp).2 hdr⟩

end BoxMoments.Conflicts
