module

public import BoxMoments.Pairing.Colours

/-!
# Classes for fixed depths

For an occupied cell, equality of a first or second label forces equality
of the corresponding integer inputs modulo the lcm of the two depths.
All arguments work on subsets of the original unit lists.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

def InClass (s : Finset ℤ) (h : ℕ) := ∀ x ∈ s, ∀ y ∈ s, (h : ℤ) ∣ y-x

theorem InClass.mono {s t : Finset ℤ} {h : ℕ} (hc : InClass s h) (hs : t ⊆ s) : InClass t h :=
  fun _ hx _ hy => hc _ (hs hx) _ (hs hy)

variable {q a b : ℕ} [NeZero q] {c d : ZMod q} {s t : Finset ℤ}

/-- Unit information available in either orientation of every occupied cell. -/
structure ClassData (c d : ZMod q) (a b : ℕ) : Prop where
  left : a ∣ q
  right : b ∣ q
  ca : IsUnit (red a c)
  da : IsUnit (red a d)
  cb : IsUnit (red b c)
  db : IsUnit (red b d)

/-- Numerical depth information used after the two targets are ordered. -/
structure Ordered (c d : ZMod q) (a b : ℕ) : Prop extends ClassData c d a b where
  order : a ≤ b
  common : Nat.gcd a b ∣ 2

theorem classData_of_cell (hf : Full c d) (hs : ∀ x ∈ s, IsUnit (x : ZMod q))
    (ht : ∀ y ∈ t, IsUnit (y : ZMod q))
    (hne : (cell (reciprocal c) (reciprocal d) s t a b).Nonempty) : ClassData c d a b := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨⟨⟨hx,hy⟩,_,hy'⟩,_,ha,hb⟩ := mem_cell.mp he
  simp only [target,dual,Pi.neg_apply,← sub_eq_add_neg] at ha hb
  have ha' := ha.symm.dvd.trans (depth_dvd _)
  have hb' := hb.symm.dvd.trans (depth_dvd _)
  obtain ⟨uc,ud⟩ := (hf.reciprocal (hs _ hx) (ht _ hy)).units ha.symm.dvd
  obtain ⟨uc',ud'⟩ := (hf.reciprocal (hs _ hx) (ht _ hy')).minus_units hb.symm.dvd
  exact ⟨ha',hb',coefficient_unit ha' (hs _ hx) uc,coefficient_unit ha' (ht _ hy) ud,
    coefficient_unit hb' (hs _ hx) uc',coefficient_unit hb' (ht _ hy') ud'⟩

theorem ordered_of_cell (hf : Full c d) (hs : ∀ x ∈ s, IsUnit (x : ZMod q))
    (ht : ∀ y ∈ t, IsUnit (y : ZMod q)) (ho : a ≤ b) (hg : Nat.gcd a b ∣ 2)
    (hne : (cell (reciprocal c) (reciprocal d) s t a b).Nonempty) : Ordered c d a b :=
  ⟨classData_of_cell hf hs ht hne,ho,hg⟩

theorem label_class {x y : ℤ} (hx : IsUnit (x : ZMod q)) (hy : IsUnit (y : ZMod q))
    (ha : a ∣ q) (hb : b ∣ q) (hc : IsUnit (red a c)) (hd : IsUnit (red b c))
    (he : red a (reciprocal c x) = red a (reciprocal c y))
    (he' : red b (reciprocal c x) = red b (reciprocal c y)) :
    (↑(Nat.lcm a b) : ℤ) ∣ y-x := by
  rw [Int.natCast_dvd]
  exact Nat.lcm_dvd (Int.natCast_dvd.mp ((input_label ha hc hx hy).mp he))
    (Int.natCast_dvd.mp ((input_label hb hd hx hy).mp he'))

theorem ClassData.first_class (h : ClassData c d a b) (hs : ∀ x ∈ s, IsUnit (x : ZMod q))
    (i : ZMod a × ZMod b) :
    InClass (fibre s (firstLabel (reciprocal c) a b) i) (Nat.lcm a b) := by
  intro x hx y hy
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hy,he'⟩ := mem_filter.mp hy
  have hl := he.trans he'.symm
  exact label_class (hs _ hx) (hs _ hy) h.left h.right h.ca h.cb
    (congrArg Prod.fst hl) (congrArg Prod.snd hl)

theorem ClassData.second_class (h : ClassData c d a b) (ht : ∀ y ∈ t, IsUnit (y : ZMod q))
    (j : ZMod a × ZMod b) :
    InClass (fibre t (secondLabel (reciprocal d) a b) j) (Nat.lcm a b) := by
  intro x hx y hy
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hy,he'⟩ := mem_filter.mp hy
  have hl := he.trans he'.symm
  exact label_class (ht _ hx) (ht _ hy) h.left h.right h.da h.db
    (neg_injective (congrArg Prod.fst hl)) (congrArg Prod.snd hl)

def phase (c d : ZMod q) := target (reciprocal c) (reciprocal d)

omit [NeZero q] in
theorem neg_reciprocal (d : ZMod q) : reciprocal (-d) = -reciprocal d := by
  funext x
  rw [Pi.neg_apply,reciprocal,reciprocal,neg_mul]

omit [NeZero q] in
theorem primitive (hf : Full c d) (hs : ∀ x ∈ s, IsUnit (x : ZMod q))
    (ht : ∀ y ∈ t, IsUnit (y : ZMod q)) :
    Primitive s t (reciprocal c) (reciprocal d) :=
  fun _ hx _ hy => hf.reciprocal (hs _ hx) (ht _ hy)

end BoxMoments.Pairing
