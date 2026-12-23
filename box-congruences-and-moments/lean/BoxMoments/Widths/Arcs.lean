module

public import BoxMoments.Widths.Dilations

/-!
# Partitioning dilated phases into short arcs

Two differences in the same respective arcs cannot cancel a central
residue. An extra coordinate modulo four serves at the dyadic prime.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {p q : ℕ}

def arc [NeZero p] (x : ZMod p) : Fin 32 :=
  ⟨32 * x.val / p,(Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
    (Nat.mul_lt_mul_of_pos_left (x.val_lt) (by decide))⟩

theorem close [NeZero p] {x y : ZMod p} (he : arc x = arc y) :
    32*x.val < 32*y.val+p := by
  have h : 32*x.val / p = 32*y.val / p := congrArg Fin.val he
  have h1 := Nat.mod_add_div (32*x.val) p
  have h2 := Nat.mod_add_div (32*y.val) p
  have h3 := Nat.mod_lt (32*x.val) (NeZero.pos p)
  rw [h] at h1
  omega

theorem away [NeZero p] {a b c d e : ZMod p} (ha : a.val ∈ centre p)
    (hb : arc b = arc c) (hd : arc d = arc e) : a + b - c + d - e ≠ 0 := by
  have h₁ := close hb
  have h₂ := close hb.symm
  have h₃ := close hd
  have h₄ := close hd.symm
  obtain ⟨hl,hr⟩ := mem_Ico.mp ha
  let u := (a.val:ℤ)+b.val-c.val+d.val-e.val
  have hu : 0 < u ∧ u < (p:ℤ) := by unfold u; omega
  have he : (u : ZMod p) = a+b-c+d-e := by simp [u]
  intro hz
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp (he.trans hz)
  have := Int.le_of_dvd hu.1 hh
  omega

attribute [local instance] nz

abbrev Label (q : ℕ) := (Primes q → Fin 32) × ZMod 4

def mark (k : Dilations q) (x : ZMod q) : Label q :=
  (fun p => arc (k p * proj p x),ZMod.cast x)

def tags (q : ℕ) : Finset (Label q) := univ

theorem tag_card (q : ℕ) : (tags q).card = 32^q.primeFactors.card * 4 := by
  simp [tags,Label,ZMod.card,Primes]

theorem same_arc {k : Dilations q} {x y : ZMod q} (h : mark k x = mark k y) (p : Primes q) :
    arc (k p * proj p x) = arc (k p * proj p y) := congrFun (congrArg Prod.fst h) p

theorem same_four {k : Dilations q} {x y : ZMod q} (h : mark k x = mark k y) (hd : 4 ∣ q) :
    ZMod.castHom hd (ZMod 4) x = ZMod.castHom hd (ZMod 4) y := congrArg Prod.snd h

theorem one_away {k : Dilations q} {x y z : ZMod q} (hx : k ∈ keep x)
    (hy : mark k y = mark k z) (p : Primes q) (hp : p.val ≠ 2) :
    proj p (x+y-z) ≠ 0 := by
  have h := away (central hx p hp) (same_arc hy p) (rfl : arc (0 : ZMod p.val) = arc 0)
  rw [add_zero,sub_zero] at h
  intro he
  apply h
  rw [← mul_add,← mul_sub,← map_add,← map_sub,he,mul_zero]

theorem two_away {k : Dilations q} {x u y z : ZMod q} (hx : k ∈ keep (x+x))
    (hu : mark k u = mark k x) (hy : mark k y = mark k z) (p : Primes q) (hp : p.val ≠ 2) :
    proj p (x+u+y-z) ≠ 0 := by
  have h := away (central hx p hp) (same_arc hu p) (same_arc hy p)
  intro he
  apply h
  rw [← mul_add,← mul_sub,← mul_add,← mul_sub,← map_add,← map_sub,← map_add,← map_sub,
    show x+x+u-x+y-z = x+u+y-z by abel,he,mul_zero]

end BoxMoments.Widths
