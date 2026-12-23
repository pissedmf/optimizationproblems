module

public import BoxMoments.Secants.Digits
public import BoxMoments.Pairing.Blocks

/-!
# A rectangle of two fixed residue classes

The target varies through a specified depth. Within a single fibre,
agreement in either coordinate is equivalent to agreement in both.
-/

@[expose] public section

open Finset

namespace BoxMoments.Secants

open Pairing

structure Panel {q : ℕ} (c d : ZMod q) (a b : ℤ) (H K D g : ℕ) (E : Points) : Prop where
  first : IsUnit c
  second : IsUnit d
  area : H*K ≤ q
  modulus : D ∣ q
  precision : q ∣ g * D^3
  box : ∀ x ∈ E, Inside a b H K x
  units : ∀ x ∈ E, IsUnit (x.1 : ZMod q) ∧ IsUnit (x.2 : ZMod q)
  target : ∀ x ∈ E, depth (phase c d x) = g
  classes : ∀ x ∈ E, ∀ y ∈ E, Same D x y

variable {q H K D g n m p k h : ℕ} {a b : ℤ} {c d t : ZMod q} {E : Points} {x y : Pt}

theorem panel_of_level {s u : Finset ℤ}
    (hc : IsUnit c) (hd : IsUnit d) (hv : H*K ≤ q) (hD : D ∣ q) (hprec : q ∣ g * D^3)
    (hs : s ⊆ units q a H) (hu : u ⊆ units q b K)
    (hi : InClass s D) (hj : InClass u D) (he : E ⊆ onLevel (reciprocal c) (reciprocal d) s u g) :
    Panel c d a b H K D g E := by
  have hh x hx := mem_product.mp (mem_filter.mp (he (show x ∈ E from hx))).1
  have hw x hx := And.intro (mem_units.mp (hs (hh x hx).1)) (mem_units.mp (hu (hh x hx).2))
  exact ⟨hc,hd,hv,hD,hprec,fun x hx => ⟨(hw x hx).1.1,(hw x hx).2.1⟩,
    fun x hx => ⟨(hw x hx).1.2,(hw x hx).2.2⟩,fun _ hx => (mem_filter.mp (he hx)).2,
    fun x hx y hy => ⟨hi _ (hh x hx).1 _ (hh y hy).1,hj _ (hh x hx).2 _ (hh y hy).2⟩⟩

theorem Same.combine (hx : Same m x y) (hy : Same n x y) : Same (Nat.lcm m n) x y := by
  unfold Same
  rw [Int.natCast_dvd,Int.natCast_dvd]
  exact ⟨Nat.lcm_dvd (Int.natCast_dvd.mp hx.1) (Int.natCast_dvd.mp hy.1),
    Nat.lcm_dvd (Int.natCast_dvd.mp hx.2) (Int.natCast_dvd.mp hy.2)⟩

theorem Same.product (hx : Same m x y) (hy : Same n x y) (h : m.Coprime n) :
    Same (m*n) x y := by
  rw [← h.lcm_eq_mul]
  exact hx.combine hy

namespace Panel

variable (P : Panel c d a b H K D g E)

include P

theorem at_point (hx : x ∈ E) (he : phase c d x = t) : At c d t x :=
  ⟨(P.units x hx).1,(P.units x hx).2,he⟩

variable [NeZero q]

theorem agree (hx : x ∈ E) (hy : y ∈ E) (he : phase c d x = phase c d y)
    (hn : n ∣ q) (h : (n:ℤ) ∣ y.1-x.1) : Same n x y :=
  ⟨h,((P.at_point hx he).matching (P.at_point hy rfl) P.first P.second hn).mp h⟩

theorem unique (hx : x ∈ E) (hy : y ∈ E) (he : phase c d x = phase c d y)
    (hn : H ≤ n ∨ K ≤ n) (hs : Same n x y) : x = y := by
  have ix := P.box x hx
  have iy := P.box y hy
  have hp : 0 < H ∧ 0 < K := by simp only [Inside,mem_interval] at ix; omega
  have hv := (P.at_point hx he).matching (P.at_point hy rfl) P.first P.second (dvd_refl q)
  rcases hn with hn | hn
  · have hl := interval_eq hn ix.1 iy.1 hs.1
    exact Prod.ext hl (interval_eq ((Nat.le_mul_of_pos_left _ hp.1).trans P.area)
      ix.2 iy.2 (hv.mp (by rw [hl,sub_self]; exact dvd_zero _)))
  have hr := interval_eq hn ix.2 iy.2 hs.2
  exact Prod.ext (interval_eq ((Nat.le_mul_of_pos_right _ hp.2).trans P.area)
    ix.1 iy.1 (hv.mpr (by rw [hr,sub_self]; exact dvd_zero _))) hr

end Panel

end BoxMoments.Secants
