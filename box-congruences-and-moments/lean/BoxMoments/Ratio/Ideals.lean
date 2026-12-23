module

public import BoxMoments.Ratio.Integral

/-!
# Specializing the ideals I, J and L of the differential argument
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Pairing.Local.Ratio

variable {R : Type*} [CommRing R]

def changes (F : R[X]) := Ideal.span (Set.range fun i : ℕ => F.coeff (i+1))

def topPair (m n b c : ℕ) (F G : R[X]) : R × R :=
  ((F.coeff m)^b * (G.coeff 0)^c, (G.coeff n)^c * (F.coeff 0)^b)

def pairIdeal (z : R × R) : Ideal R := Ideal.span {z.1,z.2}

def budgetIdeal (m n b c w : ℕ) (F G : R[X]) :=
  (changes F ⊔ changes G) * changes (F*G) * (pairIdeal (topPair m n b c F G))^w

variable {p f g i j m n : ℕ} {F G : R[X]}

theorem changes_le (φ : R →+* ℤ) (hf : High p i (F.map φ)) :
    Ideal.map φ (changes F) ≤ Ideal.span {(p : ℤ)^i} := by
  rw [Ideal.map_le_iff_le_comap,changes,Ideal.span_le]
  rintro _ ⟨a,rfl⟩
  rw [SetLike.mem_coe,Ideal.mem_comap,Ideal.mem_span_singleton,← coeff_map]
  exact hf _ (Nat.succ_pos _)

theorem pairIdeal_le (φ : R →+* ℤ) (b c : ℕ)
    (hf : (p : ℤ)^f ∣ (F.map φ).coeff m) (hg : (p : ℤ)^g ∣ (G.map φ).coeff n) :
    Ideal.map φ (pairIdeal (topPair m n b c F G)) ≤
      Ideal.span {(p : ℤ)^min (f*b) (g*c)} := by
  rw [Ideal.map_le_iff_le_comap,pairIdeal,Ideal.span_le]
  intro z hz
  rw [SetLike.mem_coe,Ideal.mem_comap,Ideal.mem_span_singleton]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · simp only [topPair,_root_.map_mul,_root_.map_pow,← coeff_map]
    refine (pow_dvd_pow _ (min_le_left _ _)).trans ?_
    rw [pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hf _) _
  · simp only [topPair,_root_.map_mul,_root_.map_pow,← coeff_map]
    refine (pow_dvd_pow _ (min_le_right _ _)).trans ?_
    rw [pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hg _) _

theorem ideal_le (φ : R →+* ℤ) (b c w : ℕ)
    (h : Conditions p m n f g i j (F.map φ) (G.map φ)) :
    Ideal.map φ (budgetIdeal m n b c w F G) ≤
      Ideal.span {(p : ℤ)^(i+j + min (f*b) (g*c)*w)} := by
  have htop := pairIdeal_le (p := p) (F := F) (G := G) (m := m) (n := n) φ b c
    (f := f) (g := g) (by rw [← h.first]; exact h.leadF.1)
    (by rw [← h.second]; exact h.leadG.1)
  have hprod : High p j ((F*G).map φ) := by rw [Polynomial.map_mul]; exact h.highFG
  rw [budgetIdeal,Ideal.map_mul,Ideal.map_mul,Ideal.map_sup,Ideal.map_pow]
  have hu := Ideal.mul_mono (Ideal.mul_mono (sup_le (changes_le φ h.highF)
    (changes_le φ h.highG)) (changes_le φ hprod)) (ideal_pow_mono htop w)
  rwa [Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton,← pow_add,← pow_mul,← pow_add] at hu

end BoxMoments.Pairing.Local.Ratio
