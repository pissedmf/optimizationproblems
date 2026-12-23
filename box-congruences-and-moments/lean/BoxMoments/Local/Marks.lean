module

public import BoxMoments.Local.Gain

/-!
# A fixed alphabet for all auxiliary residue tests
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

abbrev Mark (D : ℕ) := Fin (D+1) × ZMod 4 × ZMod 4 × ZMod 4

theorem marks (c d : ℤ) (s : ℕ) {p m n D : ℕ} (hp : p.Prime) (hm : m ≤ D) (hn : n ≤ D) :
    ∃ l : ℤ × ℤ → Mark D, ∀ z w, l z = l w → Marked c d p s m n z w := by
  let T := digit c d p s
  have hr : ∃ f : ℤ → Fin (D+1), ∀ x y, f x = f y → (p : ℤ) ∣ x^gap m n-y^gap m n →
      gap m n ≠ 0 → (p : ℤ) ∣ x-y := by
    rcases eq_or_ne (gap m n) 0 with h | h
    · exact ⟨fun _ => 0,fun _ _ _ _ hn => (hn h).elim⟩
    obtain ⟨f,hf⟩ := power_marks hp (Nat.pos_of_ne_zero h) ((gap_le hm hn).trans (Nat.le_succ D))
    exact ⟨f,fun x y he hx _ => hf x y he hx⟩
  obtain ⟨f,hf⟩ := hr
  refine ⟨fun z => (f (T z),T z,z.1,z.2),?_⟩
  intro z w he
  simp only [Prod.mk.injEq] at he
  refine ⟨fun h hg => hf _ _ he.1 h hg,fun _ => ?_,fun _ => ?_⟩
  · exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he.2.1.symm
  · have ht : ((w.2*z.1 : ℤ) : ZMod 4) = ((z.2*w.1 : ℤ) : ZMod 4) := by
      rw [Int.cast_mul,Int.cast_mul,he.2.2.1,he.2.2.2]
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ht

end BoxMoments.Pairing.Local
