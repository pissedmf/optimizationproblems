module

public import BoxMoments.Support.Collision

/-!
# Linear tests at the auxiliary prime

Along any integral line on which the constant or the slope is a
unit at the auxiliary primes, at most one fixed integer can fail.
The primes need only tend to infinity along the ultrafilter.
-/

@[expose] public section

noncomputable section

open Filter Finset

namespace BoxMoments.Support

open Asymptotic

variable {p : ℕ → ℕ} {S : Scale}

/-- A sequence of auxiliary primes tending to infinity. -/
structure Places (p : ℕ → ℕ) : Prop where
  prime : ∀ᶠ i in U, (p i).Prime
  grows : ∀ n : ℕ, ∀ᶠ i in U, n < p i

theorem Collision.places {ι : Type*} {T V : Sites ι} {t σ : ℝ} {a : ℕ → (ι → ℤ) → ℕ}
    (hc : Collision S T t σ a p V) (hs : 0 < σ) : Places p := by
  refine ⟨hc.prime,fun n => ?_⟩
  filter_upwards [hc.large,S.dominates hs n] with i hi he
  exact Nat.cast_lt.mp (he.trans hi)

/-- Nonzero in the residue fields on an ultrafilter-large set. -/
def UnitAt (p : ℕ → ℕ) (d : S.source) :=
  ∀ᶠ i in U, (S.read i d : ZMod (p i)) ≠ 0

theorem unit_iff {d : S.source} : UnitAt p d ↔
    ∀ᶠ i in U, ¬ p i ∣ (S.read i d).natAbs := by
  simp only [UnitAt,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]

variable {a b : S.source}

theorem UnitAt.nonzero (h : UnitAt p a) : S.reduce a ≠ 0 := by
  rw [Scale.reduce_ne]
  filter_upwards [h] with i hi e
  exact hi (by rw [e,Int.cast_zero])

theorem UnitAt.mul (ha : UnitAt p a) (hb : UnitAt p b) (hp : Places p) : UnitAt p (a*b) := by
  filter_upwards [ha,hb,hp.prime] with i hi hj hl
  have : Fact (p i).Prime := ⟨hl⟩
  rw [map_mul,Int.cast_mul]
  exact mul_ne_zero hi hj

theorem UnitAt.left (h : UnitAt p (a*b)) : UnitAt p a := by
  filter_upwards [h] with i hi
  rw [map_mul,Int.cast_mul] at hi
  exact left_ne_zero_of_mul hi

theorem UnitAt.right (h : UnitAt p (a*b)) : UnitAt p b := by
  rw [mul_comm] at h
  exact h.left

theorem Places.constant (hp : Places p) {d : ℤ} (hd : d ≠ 0) : UnitAt p (d : S.source) := by
  rw [unit_iff]
  filter_upwards [hp.grows d.natAbs] with i hi
  rw [map_intCast,Int.cast_id]
  exact fun h => hi.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) h)

theorem Places.affine (hp : Places p) (h : UnitAt p a ∨ UnitAt p b) :
    ∀ᶠ n : ℕ in atTop, UnitAt p (a + (n : S.source)*b) := by
  have hu : Set.Subsingleton {n : ℕ | ¬ UnitAt p (a + (n : S.source)*b)} := by
    intro m hm n hn
    by_contra hne
    have hg := hp.constant (S := S) (d := (m : ℤ) - n)
      (sub_ne_zero.mpr (by exact_mod_cast hne))
    change ¬∀ᶠ i in U, (S.read i (a + (m : S.source)*b) : ZMod (p i)) ≠ 0 at hm
    change ¬∀ᶠ i in U, (S.read i (a + (n : S.source)*b) : ZMod (p i)) ≠ 0 at hn
    push Not at hm hn
    have hv : ∀ᶠ i in U, (S.read i a : ZMod (p i)) ≠ 0 ∨
        (S.read i b : ZMod (p i)) ≠ 0 :=
      h.elim (fun ha => Eventually.mono ha fun _ hi => Or.inl hi)
        (fun hb => Eventually.mono hb fun _ hi => Or.inr hi)
    obtain ⟨i,hi,hj,hk,hl,hr⟩ := (hm.and (hn.and (hg.and (hp.prime.and hv)))).exists
    have : Fact (p i).Prime := ⟨hl⟩
    simp only [map_add,map_mul,map_natCast,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hi hj
    simp only [map_sub,map_natCast,Int.cast_sub,Int.cast_natCast] at hk
    have hb : (S.read i b : ZMod (p i)) = 0 := by
      apply (mul_eq_zero.mp (show ((m : ZMod (p i)) - n) * S.read i b = 0 by
        linear_combination hi - hj)).resolve_left hk
    rw [hb,mul_zero,add_zero] at hi
    exact hr.elim (fun h => h hi) (fun h => h hb)
  obtain ⟨B,hB⟩ := hu.finite.bddAbove
  filter_upwards [eventually_gt_atTop B] with n hn
  by_contra hg
  exact hn.not_ge (hB hg)

end BoxMoments.Support
