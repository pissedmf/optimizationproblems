module

public import BoxMoments.Obstruction.Site

/-!
# Rotating a diagonal site and reading the three signed phases
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction.Site

open Finset Pairing Triples Adelic Conflicts

variable {q P p r s : ℕ} {a : Parameters}

def turn (S : Site q p r s a) : Site q r s p (rotate a) where
  x := ![S.x 1,S.x 2,S.x 0]
  c := ![S.c 1,S.c 2,S.c 0]
  first := S.second
  second := S.third
  third := S.first

def reading (v : Triples.Reading) : Triples.Reading := ![0,3,1,2] v

def target (S : Site q p r s a) (v : Triples.Reading) := Triples.read S.c (S.x,S.x) v

theorem turn_target (S : Site q p r s a) (v : Triples.Reading) :
    S.turn.target (reading v) = S.target v := by
  have he (w : Triples.Reading) (x : Point) : (Triples.exchange w (x,x)).1 = x := by
    funext i; simp [Triples.exchange]
  simp only [target,Triples.read,he,Adelic.part,Fin.sum_univ_three,signed_value]
  have h0 : sign (reading v) 0 = sign v 1 := by fin_cases v <;> decide
  have h1 : sign (reading v) 1 = sign v 2 := by fin_cases v <;> decide
  have h2 : sign (reading v) 2 = sign v 0 := by fin_cases v <;> decide
  rw [h0,h1,h2]
  simp [turn,add_comm,add_assoc]

variable [NeZero q] (S : Site q p r s a)

theorem reduced (hq : q = p^5*r^5*s^5) (v : Triples.Reading) :
    red (p^5) (S.target v) = phase p (sign v 0) (sign v 1) ∧
    red (r^5) (S.target v) = phase r (sign v 1) (sign v 2) ∧
    red (s^5) (S.target v) = phase s (sign v 2) (sign v 0) := by
  have hd : p^5*r^5 ∣ q := hq.symm ▸ dvd_mul_right _ _
  have h₁ := S.reduce_sum v ((dvd_mul_right _ _).trans hd)
  have h₂ := S.turn.reduce_sum (reading v) ((dvd_mul_left _ _).trans hd)
  have h₃ := S.turn.turn.reduce_sum (reading (reading v))
    (show s^5 ∣ q from hq.symm ▸ dvd_mul_left _ _)
  change red _ (S.turn.target _) = _ at h₂
  change red _ (S.turn.turn.target _) = _ at h₃
  rw [turn_target] at h₂
  rw [turn_target,turn_target] at h₃
  have e₁ : sign (reading v) 0 = sign v 1 := by fin_cases v <;> decide
  have e₂ : sign (reading v) 1 = sign v 2 := by fin_cases v <;> decide
  have e₃ : sign (reading (reading v)) 0 = sign v 2 := by fin_cases v <;> decide
  have e₄ : sign (reading (reading v)) 1 = sign v 0 := by fin_cases v <;> decide
  rw [e₁,e₂] at h₂
  rw [e₃,e₄] at h₃
  exact ⟨h₁,h₂,h₃⟩

def Corresponds (S : Site q p r s a) :=
  ∀ σ u v : ℤ,
    reciprocal (red (p^5) (S.c 0)) (offset p s (S.x 0) u) +
      (σ:ZMod (p^5))*reciprocal (red (p^5) (S.c 1)) (offset p r (S.x 1) v) =
        (1:ZMod (p^5)) + (σ:ZMod (p^5))*(p-1:ZMod (p^5)) ↔
      (↑(p^4):ℤ) ∣ (law p s r a.1 σ).eval u v

omit [NeZero q] in
theorem corresponds (h : Primes P p r s) (ha : a ∈ choices P) : S.Corresponds :=
  fun σ u v => local_equation h.hp (parameter_unit h.hp h.lowP (mem_product.mp ha).1)
    S.first.xp S.second.xs S.first.cp S.second.cs s r σ u v

end BoxMoments.Obstruction.Site
