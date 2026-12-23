module

public import BoxMoments.Pairing.Groups

/-!
# Grouping by degrees and the two gcds of leading coefficients
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

structure Key where
  m : ℕ
  n : ℕ
  X : ℕ
  Y : ℕ
  deriving DecidableEq

structure Entry where
  m : ℕ
  n : ℕ
  u : ℤ
  v : ℤ
  deriving Inhabited

namespace Key

variable (k : Key)

def first := k.n / Nat.gcd k.n k.m
def second := k.m / Nat.gcd k.n k.m

def grid (q D : ℕ) :=
  ((range (D+1) ×ˢ range (D+1)) ×ˢ (q.divisors ×ˢ q.divisors)).image
    fun x => Key.mk x.1.1 x.1.2 x.2.1 x.2.2

theorem grid_size (q D : ℕ) : (grid q D).card ≤ (D+1)^2 * q.divisors.card^2 := by
  unfold grid
  refine card_image_le.trans_eq ?_
  simp [sq]

structure Good (q a h H K D A : ℕ) : Prop where
  posm : 0 < k.m
  posn : 0 < k.n
  bdM : k.m ≤ D
  bdN : k.n ≤ D
  posX : 0 < k.X
  posY : 0 < k.Y
  bdX : k.X ≤ A*H
  bdY : k.Y ≤ A*K
  dvdX : k.X ∣ q
  dvdY : k.Y ∣ q
  lowX : h ∣ k.X
  lowY : h ∣ k.Y
  top : q ∣ a * (k.X*k.Y)

variable {k} {q a h H K D A : ℕ} (hk : k.Good q a h H K D A)

include hk

theorem Good.mem (hq : q ≠ 0) : k ∈ grid q D := by
  exact mem_image.mpr ⟨((k.m,k.n),(k.X,k.Y)),mem_product.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk.bdM),
      mem_range.mpr (Nat.lt_succ_of_le hk.bdN)⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hk.dvdX,hq⟩,Nat.mem_divisors.mpr ⟨hk.dvdY,hq⟩⟩⟩,rfl⟩

theorem Good.powers : k.first.Coprime k.second ∧ k.first ≤ D ∧ k.second ≤ D :=
  ⟨Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hk.posn),
    (Nat.div_le_self _ _).trans hk.bdN,(Nat.div_le_self _ _).trans hk.bdM⟩

end Key

variable {q a b h H K D A : ℕ} {c d : ZMod q} {e : ℤ × ℤ} {E : Points}

def Entry.key (w : Entry) (q : ℕ) : Key :=
  ⟨w.m,w.n,part q w.u,part q w.v⟩

def Entry.pair (w : Entry) (k : Key) : ℤ × ℤ :=
  (w.u / (k.X : ℤ),w.v / (k.Y : ℤ))

def Witness.entry (W : Witness c d H K h D A e) : Entry := ⟨W.m,W.n,W.u,W.v⟩

theorem Witness.good (W : Witness c d H K h D A e) (hq : 0 < q)
    (hh : h ∣ q) (he : depth (phase c d e) = a) :
    (W.entry.key q).Good q a h H K D A := by
  have hu := Int.natAbs_pos.mpr W.nonzero.1
  have hv := Int.natAbs_pos.mpr W.nonzero.2
  have hw := W.degrees
  exact ⟨hw.1,hw.2.2.1,hw.2.1,hw.2.2.2,Nat.gcd_pos_of_pos_left _ hq,
    Nat.gcd_pos_of_pos_left _ hq,(Nat.le_of_dvd hu (part_dvd_abs q W.u)).trans W.sizes.1,
    (Nat.le_of_dvd hv (part_dvd_abs q W.v)).trans W.sizes.2,part_dvd q W.u,part_dvd q W.v,
    (W.classes hh).1,(W.classes hh).2,by rw [← he]; exact W.top⟩

theorem Witness.box (W : Witness c d H K h D A e) {k : Key} (hk : W.entry.key q = k) :
    (W.entry.pair k).1.natAbs ≤ A*H/k.X ∧ (W.entry.pair k).2.natAbs ≤ A*K/k.Y := by
  subst k
  have hd (u : ℤ) : (part q u : ℤ) ∣ u := Int.natCast_dvd.mpr (part_dvd_abs _ _)
  simp only [Entry.key,Entry.pair,Int.natAbs_ediv_of_dvd (hd _),Int.natAbs_natCast]
  exact ⟨Nat.div_le_div_right W.sizes.1,Nat.div_le_div_right W.sizes.2⟩

def Realized (c d : ZMod q) (H K h D A : ℕ) (E : Points) (f : ℤ × ℤ → Entry) :=
  ∀ z ∈ E, ∃ W : Witness c d H K h D A z, W.entry = f z

theorem Certified.realize (hE : Certified c d H K h D A E) :
    ∃ f, Realized c d H K h D A E f := by
  classical
  let f (z : ℤ × ℤ) := if hz : z ∈ E then (hE z hz).some.entry else default
  exact ⟨f,fun z hz => ⟨(hE z hz).some,by simp [f,hz]⟩⟩

end BoxMoments.Pairing
