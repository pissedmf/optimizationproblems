module

public import BoxMoments.EdgeWidths.Rounding

/-!
# Choosing the central edge before choosing the signs
-/

@[expose] public section

noncomputable section

namespace BoxMoments.EdgeWidths

open Finset Triples Adelic Cycles Reductions Conflicts

def Band (N : Powers) := (N.a = 3 ∨ N.a = 4) ∧ (N.b = 3 ∨ N.b = 4) ∧ (N.d = 3 ∨ N.d = 4)

def Cubes (N : Powers) :=
  N.a = 3 ∧ N.b = 3 ∧ N.d = 3 ∧ N.p ≤ N.s ∧ N.p ≤ N.r

def Four (D : Layout) (N : Powers) (H : Index → ℕ) :=
  N.a = 4 ∧ (H D.k ≤ (N.s*N.r)^2 ∨ (N.d = 3 ∧ H D.i ≤ (N.p*N.s)^2) ∨
    (N.b = 3 ∧ H D.j ≤ (N.p*N.r)^2))

def Chosen (D : Layout) (N : Powers) (H : Index → ℕ) := Cubes N ∨ Four D N H

variable {N : Powers} {H : Index → ℕ} {D : Layout}

theorem Band.turn (h : Band N) : Band N.turn := ⟨h.2.2,h.1,h.2.1⟩

theorem Band.small (D : Layout) (h : Band N) (hv : size H univ ≤ N.Q) :
    H D.k ≤ (N.s*N.r)^2 ∨ H D.i ≤ (N.p*N.s)^2 ∨ H D.j ≤ (N.p*N.r)^2 := by
  by_contra! ht
  have hu : N.Q ≤ N.p^4*N.s^4*N.r^4 := by
    unfold Band at h
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right N.hp.pos (by omega))
      (Nat.pow_le_pow_right N.hs.pos (by omega))) (Nat.pow_le_pow_right N.hr.pos (by omega))
  rw [size,D.prod] at hv
  have hl := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ht.2.1 ht.2.2) ht.1
  apply hl.not_ge
  exact (hv.trans hu).trans_eq (by ring)

theorem Band.choose (D : Layout) (h : Band N) (hv : size H univ ≤ N.Q) :
    Chosen D N H ∨ Chosen D.turn N.turn H ∨ Chosen D.turn.turn N.turn.turn H := by
  have hs := h.small D hv
  change (Cubes N ∨ Four D N H) ∨ (Cubes N.turn ∨ Four D.turn N.turn H) ∨
      (Cubes N.turn.turn ∨ Four D.turn.turn N.turn.turn H)
  simp only [Band,Cubes,Four,Powers.turn,Layout.turn,mul_comm N.r N.s,
    mul_comm N.r N.p,mul_comm N.s N.p] at h hs ⊢
  by_cases hall : N.a = 3 ∧ N.b = 3 ∧ N.d = 3
  · have hm : (N.p ≤ N.s ∧ N.p ≤ N.r) ∨ (N.r ≤ N.p ∧ N.r ≤ N.s) ∨
        (N.s ≤ N.r ∧ N.s ≤ N.p) := by omega
    rcases hm with hp|hr|hu
    · exact Or.inl (Or.inl ⟨hall.1,hall.2.1,hall.2.2,hp⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨hall.2.2,hall.1,hall.2.1,hr⟩))
    exact Or.inr (Or.inr (Or.inl ⟨hall.2.1,hall.2.2,hall.1,hu⟩))
  grind only

theorem select {m : Index → ℕ} (hm : N.Orders D m) (h : Band N) (hv : size H univ ≤ N.Q) :
    ∃ (D' : Layout) (N' : Powers), N'.Orders D' m ∧ N'.Q = N.Q ∧
      Band N' ∧ Chosen D' N' H := by
  rcases h.choose D hv with h₁|h₂|h₃
  · exact ⟨_,_,hm,rfl,h,h₁⟩
  · exact ⟨_,_,hm.turn,N.turn_Q,h.turn,h₂⟩
  exact ⟨_,_,hm.turn.turn,N.turn.turn_Q.trans N.turn_Q,h.turn.turn,h₃⟩

end BoxMoments.EdgeWidths
