module

public import BoxMoments.Pairing.Primitive

/-!
# Opposite phases

At each prime compare the canonical representatives of a residue and
its negative. One additional comparison modulo four accounts for the
only possible shared digit of the two targets.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q a b : ℕ} [NeZero q]

def side {m : ℕ} (x : ZMod m) := decide (x.val ≤ (-x).val)

theorem side_neg {m : ℕ} [NeZero m] {x : ZMod m} (hu : IsUnit x)
    (h : side x = side (-x)) : m ∣ 2 := by
  have he : x = -x := by
    apply ZMod.val_injective
    simp only [side, neg_neg,decide_eq_decide] at h
    omega
  have h0 : (2 : ZMod m) = 0 := hu.mul_right_cancel (by
    rw [zero_mul,two_mul,← eq_neg_iff_add_eq_zero]
    exact he)
  exact (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa only [Nat.cast_ofNat] using h0)

def colour (x : ZMod q) : (q.primeFactors → Bool) × Bool :=
  (fun p => side (red p.val x), side (red 4 x))

omit [NeZero q] in
theorem colour_count {α : Type*} (u : α → ZMod q) (t : Finset α) :
    (t.image (fun y => colour (u y))).card ≤ 2^q.primeFactors.card * 2 := by
  refine card_le_univ _ |>.trans ?_
  simp

theorem common_digit {c d e : ZMod q} (h : Full c d) (ha : a ∣ depth (c+d))
    (hb : a ∣ depth (c-e)) (he : side (red a d) = side (red a e)) : a ∣ 2 := by
  let : NeZero a := ⟨(Nat.pos_of_dvd_of_pos ha (depth_pos _)).ne'⟩
  have hh : red a e = -red a d := (match_sub hb).symm.trans (match_add ha)
  rw [hh] at he
  exact side_neg (h.units ha).2 he

theorem common_two {c d e : ZMod q} (h : Full c d) (ha : a ∣ depth (c+d))
    (hb : a ∣ depth (c-e)) (he : colour d = colour e) : a ∣ 2 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  rcases k with _ | k
  · simp
  have hd := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hk
  have hm := Nat.mem_primeFactors.mpr ⟨hp, (hd.trans ha).trans (depth_dvd _),NeZero.ne _⟩
  have hh : p ∣ 2 := common_digit h (hd.trans ha) (hd.trans hb)
    (congrFun (congrArg Prod.fst he) ⟨p,hm⟩)
  have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
  subst p
  rcases k with _ | k
  · simp
  have h4 : 4 ∣ a := (Nat.pow_dvd_pow 2 (show 2 ≤ k+1+1 by omega)).trans hk
  exact False.elim ((show ¬4 ∣ 2 by decide)
    (common_digit h (h4.trans ha) (h4.trans hb) (congrArg Prod.snd he)))

variable {α β : Type*} {s : Finset α} {t : Finset β} {z : α → ZMod q} {u : β → ZMod q}

def Primitive (s : Finset α) (t : Finset β) (z : α → ZMod q) (u : β → ZMod q) :=
  ∀ x ∈ s, ∀ y ∈ t, Full (z x) (u y)

def Uniform (t : Finset β) (u : β → ZMod q) := ∀ x ∈ t, ∀ y ∈ t, colour (u x) = colour (u y)

theorem shared (h : Primitive s t z u) (hu : Uniform t u) (hs : (cell z u s t a b).Nonempty) :
    Nat.gcd a b ∣ 2 := by
  obtain ⟨e,he⟩ := hs
  obtain ⟨⟨⟨hx,hy⟩,_,hy'⟩,_,ha,hb⟩ := mem_cell.mp he
  simp only [target,dual,Pi.neg_apply,← sub_eq_add_neg] at ha hb
  exact common_two (h _ hx _ hy) ((Nat.gcd_dvd_left a b).trans ha.symm.dvd)
    ((Nat.gcd_dvd_right a b).trans hb.symm.dvd) (hu _ hy _ hy')

end BoxMoments.Pairing
