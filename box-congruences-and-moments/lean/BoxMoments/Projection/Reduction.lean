module

public import BoxMoments.Projection.Gram

/-!
# Reducing the dual basis

Minimize the sum of the squared row lengths. Adding or subtracting
one row from the other keeps the oriented normal fixed, so neither
operation can decrease the sum.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods

namespace Size

variable (S : Size) {v : Triple}

def energy (a : Triple) := sq (S.stretch a)

theorem reduced (h : Nonempty (Basis v)) :
    ∃ D : Basis v, ∀ a b, cross a b = v →
      S.energy D.a + S.energy D.b ≤ S.energy a + S.energy b := by
  classical
  obtain ⟨D⟩ := h
  have H : ∃ k : ℕ, ∃ E : Basis v, (S.energy E.a + S.energy E.b).toNat = k :=
    ⟨_,D,rfl⟩
  obtain ⟨E,hE⟩ := Nat.find_spec H
  refine ⟨E,fun a b he => ?_⟩
  have hh : Nat.find H ≤ (S.energy a + S.energy b).toNat :=
    Nat.find_min' H ⟨⟨a,b,D.t,he,D.unit⟩,rfl⟩
  have h₁ : 0 ≤ S.energy a := sq_nonneg _
  have h₂ : 0 ≤ S.energy b := sq_nonneg _
  omega

theorem control (a b : Triple)
    (h₁ : S.energy a ≤ S.energy (a+b)) (h₂ : S.energy a ≤ S.energy (a-b)) :
    |2 * dot (S.stretch a) (S.stretch b)| ≤ sq (S.stretch b) := by
  rw [abs_le]
  simp only [energy,sq,dot,stretch,one,two,three,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub] at *
  constructor
  · linear_combination h₁
  linear_combination h₂

theorem choose (h : Nonempty (Basis v)) :
    ∃ D : Basis v, S.width D.a * S.width D.b ≤ 6*S.radius v := by
  obtain ⟨D,hD⟩ := S.reduced h
  have he (a b : Triple) (hh : cross a b = cross D.a D.b) :=
    hD a b (hh.trans D.normal)
  have h₁ := he D.a (D.b + D.a) (by
    simp [cross,one,two,three]; exact ⟨by ring,by ring,by ring⟩)
  have h₂ := he D.a (D.b - D.a) (by
    simp [cross,one,two,three]; exact ⟨by ring,by ring,by ring⟩)
  have h₃ := he (D.a + D.b) D.b (by
    simp [cross,one,two,three]; exact ⟨by ring,by ring,by ring⟩)
  have h₄ := he (D.a - D.b) D.b (by
    simp [cross,one,two,three]; exact ⟨by ring,by ring,by ring⟩)
  refine ⟨D,S.area D ?_ (S.control _ _ (by omega) (by omega))⟩
  rw [show dot (S.stretch D.a) (S.stretch D.b) = dot (S.stretch D.b) (S.stretch D.a)
    by simp only [dot,mul_comm]]
  exact S.control _ _ (by omega) (by omega)

end Size

end BoxMoments.Projection
