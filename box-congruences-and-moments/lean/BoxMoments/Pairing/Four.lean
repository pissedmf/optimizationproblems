module

public import BoxMoments.Moments.Two

/-!
# Four independent inputs at a prescribed target
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

/-- Each list has its own coefficient, translated interval, support and weights. -/
structure Input (q : ℕ) where
  c : ZMod q
  a : ℤ
  H : ℕ
  pos : 0 < H
  s : Finset ℤ
  sub : s ⊆ units q a H
  w : ℤ → ℂ

namespace Input

variable {q : ℕ} (i j k l : Input q) (u : ZMod q)

def norm := twoNorm i.s i.w

def score := scale₂ i.H j.H (addOrderOf i.c) (addOrderOf j.c)

def sumset := ((i.s ×ˢ j.s) ×ˢ (k.s ×ˢ l.s)).filter
  (fun e => phase i.c j.c e.1 + phase k.c l.c e.2 = u)

def quadruples := cross (sumset i j k l u) (pairWeight i.w j.w) (pairWeight k.w l.w)

def pairNorm [NeZero q] := twoNorm univ
  (profile (i.s ×ˢ j.s) (phase i.c j.c) (absolute (pairWeight i.w j.w)))

theorem mem_sumset {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ sumset i j k l u ↔
      ((e.1.1 ∈ i.s ∧ e.1.2 ∈ j.s) ∧ (e.2.1 ∈ k.s ∧ e.2.2 ∈ l.s)) ∧
      reciprocal i.c e.1.1 + reciprocal j.c e.1.2 +
        (reciprocal k.c e.2.1 + reciprocal l.c e.2.2) = u := by
  rw [sumset,mem_filter,mem_product,mem_product,mem_product]
  rfl

theorem exchange_middle : quadruples i j k l u = quadruples i k j l u := by
  let f (e : (ℤ × ℤ) × (ℤ × ℤ)) := ((e.1.1,e.2.1),(e.1.2,e.2.2))
  unfold quadruples cross
  refine sum_nbij' f f ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro e he
    have he := (mem_sumset _ _ _ _ _).mp he
    apply (mem_sumset _ _ _ _ _).mpr
    exact ⟨⟨⟨he.1.1.1,he.1.2.1⟩,⟨he.1.1.2,he.1.2.2⟩⟩,(add_add_add_comm _ _ _ _).trans he.2⟩
  · intro e he
    have he := (mem_sumset _ _ _ _ _).mp he
    apply (mem_sumset _ _ _ _ _).mpr
    exact ⟨⟨⟨he.1.1.1,he.1.2.1⟩,⟨he.1.1.2,he.1.2.2⟩⟩,(add_add_add_comm _ _ _ _).trans he.2⟩
  · intro e _
    simp only [pairWeight,f,norm_mul]
    ring

theorem exchange_last : quadruples i j k l u = quadruples i j l k u := by
  let f (e : (ℤ × ℤ) × (ℤ × ℤ)) := (e.1,e.2.swap)
  unfold quadruples cross
  refine sum_nbij' f f ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro e he
    have he := (mem_sumset _ _ _ _ _).mp he
    apply (mem_sumset _ _ _ _ _).mpr
    dsimp only [f,Prod.fst_swap,Prod.snd_swap]
    exact ⟨⟨he.1.1,he.1.2.symm⟩,by rw [add_comm (reciprocal l.c _),he.2]⟩
  · intro e he
    have he := (mem_sumset _ _ _ _ _).mp he
    apply (mem_sumset _ _ _ _ _).mpr
    dsimp only [f,Prod.fst_swap,Prod.snd_swap]
    exact ⟨⟨he.1.1,he.1.2.symm⟩,by rw [add_comm (reciprocal k.c _),he.2]⟩
  · intro e _
    simp [pairWeight,f,mul_comm]

variable [NeZero q]

theorem four_cs : quadruples i j k l u ≤ pairNorm i j * pairNorm k l := by
  let z := fun x => u - phase k.c l.c x
  have he : mass univ (profile (k.s ×ˢ l.s) z (absolute (pairWeight k.w l.w))) =
      mass univ (profile (k.s ×ˢ l.s) (phase k.c l.c) (absolute (pairWeight k.w l.w))) :=
    profile_equiv _ _ _ _ fun _ _ _ _ => sub_right_inj
  unfold pairNorm twoNorm
  rw [← he]
  exact cross_bound (phase i.c j.c) z _ _
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).2)
    (fun _ h => eq_sub_of_add_eq (mem_filter.mp h).2)

theorem pair_norm_bound {A ε : ℝ} (ha : 0 ≤ A)
    (h : BoxBound i.c j.c i.H j.H (A * vol₂ i.H j.H ^ (ε*2) * score i j)) :
    pairNorm i j ≤ √A * vol₂ i.H j.H ^ ε * √(score i j) * (i.norm * j.norm) := by
  have hv : 0 ≤ vol₂ i.H j.H := zero_le_one.trans (vol_ge_one i.pos j.pos)
  have hh := h _ _ _ i.sub _ j.sub (absolute i.w) (absolute j.w)
  rw [mass_absolute,mass_absolute,moment_eq,← pair_absolute] at hh
  refine (Real.sqrt_le_sqrt hh).trans_eq ?_
  have hs : 0 ≤ score i j := zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul ha,
    Real.sqrt_mul (mass_nonneg _ _),show ε*2 = ε*(↑(2 : ℕ) : ℝ) by norm_num,
    Real.rpow_mul_natCast hv,Real.sqrt_sq (by positivity)]
  rfl

end Input

end BoxMoments.Pairing
