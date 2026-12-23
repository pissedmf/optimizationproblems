module

public import BoxMoments.Cycles.Combine
public import BoxMoments.Triples.Joint

/-!
# Three prime powers, one absent input per prime
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Conflicts

open Finset Triples Adelic Cycles

structure Powers where
  p : ℕ
  s : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  hp : p.Prime
  hs : s.Prime
  hr : r.Prime
  ps : p ≠ s
  pr : p ≠ r
  sr : s ≠ r
  ha : 0 < a
  hb : 0 < b
  hd : 0 < d

namespace Powers

variable (N : Powers)

def M := N.p^N.a
def L := N.s^N.b
def R := N.r^N.d
def Q := N.M*N.L*N.R

theorem copPS : N.p.Coprime N.s := (Nat.coprime_primes N.hp N.hs).mpr N.ps
theorem copPR : N.p.Coprime N.r := (Nat.coprime_primes N.hp N.hr).mpr N.pr
theorem copSR : N.s.Coprime N.r := (Nat.coprime_primes N.hs N.hr).mpr N.sr

theorem posM : 0 < N.M := pow_pos N.hp.pos _
theorem posL : 0 < N.L := pow_pos N.hs.pos _
theorem posR : 0 < N.R := pow_pos N.hr.pos _
theorem pos : 0 < N.Q := Nat.mul_pos (Nat.mul_pos N.posM N.posL) N.posR

theorem copML : N.M.Coprime N.L := (N.copPS.pow_left _).pow_right _
theorem copMR : N.M.Coprime N.R := (N.copPR.pow_left _).pow_right _
theorem copLR : N.L.Coprime N.R := (N.copSR.pow_left _).pow_right _

def turn : Powers := ⟨N.r,N.p,N.s,N.d,N.a,N.b,N.hr,N.hp,N.hs,
  N.pr.symm,N.sr.symm,N.ps,N.hd,N.ha,N.hb⟩

def flip : Powers := ⟨N.p,N.r,N.s,N.a,N.d,N.b,N.hp,N.hr,N.hs,
  N.pr,N.ps,N.sr.symm,N.ha,N.hd,N.hb⟩

theorem turn_Q : N.turn.Q = N.Q := by
  change N.R*N.M*N.L = N.M*N.L*N.R
  ring

theorem flip_Q : N.flip.Q = N.Q := by
  change N.M*N.R*N.L = N.M*N.L*N.R
  ring

structure Orders (D : Layout) (m : Index → ℕ) : Prop where
  i : m D.i = N.M*N.L
  j : m D.j = N.M*N.R
  k : m D.k = N.L*N.R

def Odd := N.p ≠ 2 ∧ N.s ≠ 2 ∧ N.r ≠ 2

variable {N} {D : Layout} {m : Index → ℕ} {q : ℕ} {c : Index → ZMod q}

theorem Orders.turn (h : N.Orders D m) : N.turn.Orders D.turn m :=
  ⟨h.j.trans (mul_comm _ _),h.k.trans (mul_comm _ _),h.i⟩

theorem Orders.flip (h : N.Orders D m) : N.flip.Orders D.flip m :=
  ⟨h.j,h.i,h.k.trans (mul_comm _ _)⟩

theorem Orders.signed (h : N.Orders D (indices c)) (v : Reading) :
    N.Orders D (indices (RationalData.signed (sign v) c)) := by
  rw [signed_indices]
  exact h

theorem Orders.pair (h : N.Orders D m) : (others D.k).lcm m = N.Q := by
  rw [D.pair,lcm_insert,lcm_singleton,h.i,h.j]
  simp [Q,mul_assoc]
  exact Or.inl N.copLR.lcm_eq_mul

theorem Orders.all_pairs (h : N.Orders D m) (i : Index) : (others i).lcm m = N.Q := by
  rcases exhausted _ _ _ D.ij D.ik D.jk i with rfl|rfl|rfl
  · exact h.turn.pair.trans N.turn_Q
  · exact h.turn.turn.pair.trans (N.turn.turn_Q.trans N.turn_Q)
  exact h.pair

theorem Orders.full (h : N.Orders D m) : univ.lcm m = N.Q := by
  apply Nat.dvd_antisymm
  · refine lcm_dvd ?_
    intro l _
    rcases exhausted _ _ _ D.ij D.ik D.jk l with rfl|rfl|rfl
    · rw [h.i]; exact dvd_mul_right _ _
    · rw [h.j,Q,mul_right_comm]; exact dvd_mul_right _ _
    rw [h.k,Q,mul_assoc]; exact dvd_mul_left _ _
  nth_rw 1 [← h.pair]
  exact lcm_dvd fun _ _ => dvd_lcm (mem_univ _)

end Powers

end BoxMoments.Conflicts
