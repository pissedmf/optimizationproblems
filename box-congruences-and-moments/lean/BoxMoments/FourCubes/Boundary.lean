module

public import BoxMoments.FourCubes.Price

/-!
# Independent lengths with product the full conductor
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.FourCubes

open Triples Adelic

namespace Pattern

variable (P : Pattern)

def widths : Index → ℕ := ![P.M 0,P.M 1,P.M 2*P.M 3]

theorem large (r : Reading) : 1 < P.M r := one_lt_pow₀ (P.prime r).one_lt (by decide)

theorem positive (i : Index) : 0 < P.widths i := by
  fin_cases i
  · exact P.pos _
  · exact P.pos _
  exact Nat.mul_pos (P.pos _) (P.pos _)

theorem distinct : Function.Injective P.widths := by
  have aux {m n : ℕ} (hm : 1 < m) (h : m.Coprime n) : m ≠ n := by
    rintro rfl
    have he : m = 1 := by simpa using h.gcd_eq_one
    exact hm.ne he.symm
  have h₁ := aux (P.large 0) (P.coprime (show (0:Reading) ≠ 1 by decide))
  have h₂ := aux (P.large 0) ((P.coprime (show (0:Reading) ≠ 2 by decide)).mul_right
    (P.coprime (show (0:Reading) ≠ 3 by decide)))
  have h₃ := aux (P.large 1) ((P.coprime (show (1:Reading) ≠ 2 by decide)).mul_right
    (P.coprime (show (1:Reading) ≠ 3 by decide)))
  intro i j he
  fin_cases i <;> fin_cases j <;>
    simp [widths,h₁,h₂,h₃,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃] at he ⊢

theorem boundary : ∏ i, P.widths i = P.Q := by
  rw [Fin.prod_univ_three,Q,Fin.prod_univ_four]
  change P.M 0 * P.M 1 * (P.M 2*P.M 3) = _
  ring

theorem diagonal :
    pair ∈ equalPairs (box (fun i => units P.Q 0 (P.widths i))) (part P.coeff univ) := by
  have hx : site ∈ box (fun i => units P.Q 0 (P.widths i)) := by
    apply mem_box.mpr
    intro i
    refine mem_units.mpr ⟨?_,?_⟩
    · have hp := P.positive i
      rw [mem_interval,site]
      omega
    simp [site]
  exact mem_equalPairs.mpr ⟨⟨hx,hx⟩,rfl⟩

theorem unbounded (B : ℕ) : ∃ P : Pattern, ∀ r, B < P.p r := by
  obtain ⟨a,ha,pa⟩ := Nat.exists_infinite_primes (B+4)
  obtain ⟨b,hb,pb⟩ := Nat.exists_infinite_primes (a+1)
  obtain ⟨c,hc,pc⟩ := Nat.exists_infinite_primes (b+1)
  obtain ⟨d,hd,pd⟩ := Nat.exists_infinite_primes (c+1)
  let f : Reading → ℕ := ![a,b,c,d]
  have hp : ∀ r, (f r).Prime := by
    intro r
    fin_cases r
    · exact pa
    · exact pb
    · exact pc
    exact pd
  have h (r : Reading) : B+4 ≤ f r := by fin_cases r <;> simp [f] <;> omega
  have hi : Function.Injective f := by
    intro r s hn
    fin_cases r <;> fin_cases s <;> simp [f] at hn ⊢ <;> omega
  exact ⟨⟨f,hp,fun r => by have := h r; omega,hi⟩,
    fun r => show B < f r by have := h r; omega⟩

end Pattern

end BoxMoments.FourCubes
