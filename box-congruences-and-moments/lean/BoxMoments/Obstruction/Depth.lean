module

public import BoxMoments.Obstruction.Signs

/-!
# Exact cancellation depths at the diagonal
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction.Site

open Finset Triples Adelic Conflicts

variable {q P p r s : ℕ} {a : Parameters}

private def signedAt' {m : ℕ} (u : Bool) (x : ZMod m) := if u then -x else x

def Exact (p : ℕ) (t : ZMod q) (u v : Bool) :=
  (p ∣ t.val ↔ u = v) ∧ ¬p^2 ∣ t.val

theorem exact_of_phase {t : ZMod q} {u v : Bool} (hp : 2 < p)
    (ht : Pairing.red (p^5) t = phase p u v) : Exact p t u v := by
  have h₀ : (2:ZMod p) ≠ 0 := by
    have he : ¬p ∣ 2 := fun hd => hp.not_ge (Nat.le_of_dvd (by decide) hd)
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 2 p).not.mpr he
  have h₁ : (p:ZMod (p^2)) ≠ 0 := by
    have hp' : 0 < p := by omega
    exact (ZMod.natCast_eq_zero_iff p (p^2)).not.mpr fun hd =>
      (show p < p^2 by nlinarith).not_ge (Nat.le_of_dvd hp' hd)
  have he (m : ℕ) (hm : m ∣ p^5) : (t.val:ZMod m) = signedAt' u 1 +
      signedAt' v ((p:ZMod m)-1) := by
    have hh := congrArg (ZMod.castHom hm (ZMod m)) ht
    cases u <;> cases v <;>
      simpa only [Pairing.red,phase,signedAt,signedAt',Bool.false_eq_true,ite_false,ite_true,
        map_add,map_sub,map_natCast,map_one,map_neg] using hh
  have hz : p ∣ t.val ↔ u = v := by
    rw [← ZMod.natCast_eq_zero_iff,he _ (dvd_pow_self _ (by decide))]
    rw [ZMod.natCast_self]
    have he' : (-1:ZMod p) + -1 ≠ 0 := by
      rw [show (-1:ZMod p) + -1 = -2 by ring]
      exact neg_ne_zero.mpr h₀
    cases u <;> cases v <;> simp [signedAt',he',one_add_one_eq_two,h₀]
  refine ⟨hz,fun hd => ?_⟩
  obtain rfl := hz.mp ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hd)
  have hu := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [he _ (pow_dvd_pow _ (by decide))] at hu
  apply h₁
  cases u <;> simp only [signedAt',Bool.false_eq_true,ite_false,ite_true] at hu
  · linear_combination hu
  linear_combination -hu

variable [NeZero q] (S : Site q p r s a)

theorem depths (h : Primes P p r s) (hq : q = p^5*r^5*s^5) (v : Reading) :
    Exact p (S.target v) (sign v 0) (sign v 1) ∧
    Exact r (S.target v) (sign v 1) (sign v 2) ∧
    Exact s (S.target v) (sign v 2) (sign v 0) := by
  obtain ⟨hp,hr,hs⟩ := S.reduced hq v
  exact ⟨exact_of_phase (h.odd.trans_le h.lowP) hp,exact_of_phase (h.odd.trans_le h.lowR) hr,
    exact_of_phase (h.odd.trans_le h.lowS) hs⟩

end BoxMoments.Obstruction.Site
