module

public import BoxMoments.Ratio.Certificate

/-!
# Uniformizing the certificate over all bounded degree pairs
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Pairing.Local.Ratio

variable {m n p f g i j k B C D : ℕ} {F G : ℤ[X]}

namespace Certificate

variable (R : Certificate m n)

def cost := R.L * R.Δ * (R.P.coeff 0).natAbs
def width := max 1 (max R.P.natDegree (R.Δ^2))

theorem cost_pos : 0 < R.cost :=
  Nat.mul_pos (Nat.mul_pos R.scale R.positive) (Int.natAbs_pos.mpr R.constant)

theorem cost_ord (p : ℕ) : ord p R.cost =
    ord p R.L + ord p R.Δ + ord p (R.P.coeff 0).natAbs := by
  rw [cost,ord_mul p (Nat.mul_pos R.scale R.positive) (Int.natAbs_pos.mpr R.constant),
    ord_mul p R.scale R.positive]

theorem directed (hp : p.Prime) (hb : R.width ≤ B) (hc : R.cost ∣ C) (hC : 0 < C)
    (hk : 0 < k) (he : k + f + g + ord p C ≤ i+j)
    (hg : g * (m / Nat.gcd n m) ≤ f * (n / Nat.gcd n m)) :
    ∃ l : ℤ[X] → ℤ[X] → Fin B,
      ∀ F G F' G' : ℤ[X], Conditions p m n f g i j F G → Conditions p m n f g i j F' G' →
      l F G = l F' G' →
      Same (p^k) (leading p f g (n / Nat.gcd n m) (m / Nat.gcd n m) F G)
        (leading p f g (n / Nat.gcd n m) (m / Nat.gcd n m) F' G') := by
  let b := n / Nat.gcd n m
  let c := m / Nat.gcd n m
  let t := k + ord p R.Δ + ord p (R.P.coeff 0).natAbs
  obtain ⟨h1,h2,h3⟩ := (show 1 ≤ B ∧ R.P.natDegree ≤ B ∧ R.Δ^2 ≤ B by
    simpa only [width,max_le_iff] using hb)
  obtain ⟨l,hl⟩ := hom_marks (f*b-g*c) hp R.bezout R.positive R.constant h1 h2 h3 hk
    (le_refl t)
  have hcost := ord_le p hc hC
  rw [R.cost_ord] at hcost
  have hprec : t+f+g+ord p R.L ≤ i+j := by unfold t; omega
  have hh (F G : ℤ[X]) (h : Conditions p m n f g i j F G) :=
    leading_hom hp h R.scale hg hprec (R.bound p f g i j hp F G h hg)
  exact ⟨fun F G => l (leading p f g b c F G),fun F G F' G' h h' =>
    hl _ _ (leading_regular hp b c h) (leading_regular hp b c h') (hh _ _ h) (hh _ _ h')⟩

end Certificate

theorem switch (h : Conditions p m n f g i j F G) : Conditions p n m g f i j G F :=
  ⟨h.second,h.first,h.unitG,h.unitF,h.leadG,h.leadF,h.highG,h.highF,by
    rw [mul_comm]; exact h.highFG⟩

theorem flip {N b c : ℕ} {F' G' : ℤ[X]}
    (h : Same N (leading p g f c b G F) (leading p g f c b G' F')) :
    Same N (leading p f g b c F G) (leading p f g b c F' G') := by
  simp only [Same,leading] at h ⊢
  rw [mul_comm ((strip p f F.leadingCoeff)^b * _),
    mul_comm ((strip p f F'.leadingCoeff)^b * _)]
  exact h.symm

def Certificates : Prop := ∀ m n : ℕ, 0 < m → 0 < n → Nonempty (Certificate m n)

theorem uniform (h : Certificates) (D : ℕ) :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ m n : ℕ, 0 < m → 0 < n → m ≤ D → n ≤ D →
      ∃ R : Certificate m n, R.width ≤ B ∧ R.cost ∣ C := by
  let I := {x : Fin (D+1) × Fin (D+1) // 0 < x.1.val ∧ 0 < x.2.val}
  let R := fun x : I => (h _ _ x.property.1 x.property.2).some
  obtain ⟨M,hM⟩ := Finite.exists_le (fun i : I => max (R i).width (R i).cost)
  refine ⟨M+1,M.factorial,Nat.succ_pos _,Nat.factorial_pos _,?_⟩
  intro m n hm hn hmd hnd
  let i : I := ⟨(⟨m,Nat.lt_succ_of_le hmd⟩,⟨n,Nat.lt_succ_of_le hnd⟩),hm,hn⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp (hM i)
  exact ⟨R i,ha.trans (Nat.le_succ _),Nat.dvd_factorial (R i).cost_pos hb⟩

theorem leading_bound (h : Certificates) : LeadingBound := by
  intro D
  obtain ⟨B,C,hB,hC,hr⟩ := uniform h D
  refine ⟨B,C,hB,hC,?_⟩
  intro p m n f g i j k hp hm hn hmd hnd hk he
  rcases le_total (g * (m / Nat.gcd n m)) (f * (n / Nat.gcd n m)) with hg | hf
  · obtain ⟨R,hb,hc⟩ := hr m n hm hn hmd hnd
    exact R.directed hp hb hc hC hk he hg
  · obtain ⟨R,hb,hc⟩ := hr n m hn hm hnd hmd
    rw [Nat.gcd_comm n m] at hf ⊢
    obtain ⟨l,hl⟩ := R.directed hp hb hc hC hk (by omega : k+g+f+ord p C ≤ i+j) hf
    exact ⟨fun F G => l G F,fun F G F' G' h₁ h₂ heq =>
      flip (hl G F G' F' (switch h₁) (switch h₂) heq)⟩

end BoxMoments.Pairing.Local.Ratio
