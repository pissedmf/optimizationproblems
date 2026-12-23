module

public import BoxMoments.Reductions.Higher
public import BoxMoments.Pairing.Curve

/-!
# From reciprocal frequencies to the three edge targets

We can use the same integer representative of the frequency on all
three edges. The omitted coefficient vanishes at the respective edge.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Reductions

open Pairing Periods Finset

variable {q p P M : ℕ} [NeZero q] {e : Link p P M} {a b c t : ZMod q} {x y z : ℤ}

structure Link.Fits (e : Link p P M) (a b c : ZMod q) : Prop where
  divides : P*M ∣ q
  first : e.c = (a.val:ℤ)
  second : e.f = (b.val:ℤ)
  absent : red (P*M) c = 0

theorem Link.Fits.at_target (h : e.Fits a b c) (hx : IsUnit (x:ZMod q))
    (hy : IsUnit (y:ZMod q)) (hz : IsUnit (z:ZMod q))
    (ht : reciprocal a x + reciprocal b y + reciprocal c z = t) :
    e.At t.val x y := by
  have hp := e.mark.trans ((dvd_mul_right _ M).trans h.divides)
  refine ⟨red_input hp hx,red_input hp hy,?_⟩
  have he : phase (red (P*M) a) (red (P*M) b) (x,y) = red (P*M) t := by
    rw [← ht,red_eq h.divides (_ + _),map_add,map_add,← red_eq h.divides,← red_eq h.divides,
      ← red_eq h.divides,red_reciprocal h.divides _ hx,red_reciprocal h.divides _ hy,
      red_reciprocal h.divides _ hz,h.absent]
    simp [phase,target,reciprocal]
  have hu := clear_phase (red_input h.divides hx) (red_input h.divides hy) he
  rw [CubeRatios.EqualAt,h.first,h.second,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,sub_eq_zero,
    mul_assoc,red] using hu

namespace Grid

structure Fits (g : Grid) (a b c : ZMod q) : Prop where
  core : g.core.Fits a b c
  left : g.left.Fits a c b
  right : g.right.Fits b c a

def target (a b c : ZMod q) (x : Triple) :=
  reciprocal a (one x) + reciprocal b (two x) + reciprocal c (three x)

def diagonal (t : ZMod q) : Triple := (t.val,t.val,t.val)

def Units (q : ℕ) (x : Triple) :=
  IsUnit (one x:ZMod q) ∧ IsUnit (two x:ZMod q) ∧ IsUnit (three x:ZMod q)

variable {g : Grid} {E : Periods.Points}

theorem Fits.diagonal (h : g.Fits a b c) {x : Triple} (hu : Units q x) :
    g.At (Grid.diagonal (target a b c x)) x := by
  refine ⟨h.core.at_target hu.1 hu.2.1 hu.2.2 rfl,
    h.left.at_target hu.1 hu.2.2 hu.2.1 ?_, h.right.at_target hu.2.1 hu.2.2 hu.1 ?_⟩ <;>
    unfold target <;> abel

theorem Fits.targets (h : g.Fits a b c) (hu : ∀ x ∈ E, Units q x) {A : Triple → Prop}
    (ht : ∀ x ∈ E, A (Grid.diagonal (target a b c x))) :
    g.Targets E (target a b c) A := by
  intro x hx
  refine ⟨_,ht x hx,fun y hy he => ?_⟩
  rw [← he]
  exact h.diagonal (hu _ hy)

end Grid

end BoxMoments.Reductions
