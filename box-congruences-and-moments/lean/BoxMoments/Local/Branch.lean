module

public import BoxMoments.Local.Cancellation

/-!
# Local relations on a group of certificates
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Pairing.Local

variable {q p H K h D A a b s i g r j : ℕ} [NeZero q]
  {c d : ZMod q} {k : Key} {z w : ℤ × ℤ}

omit [NeZero q] in
theorem branch (W : Witness c d H K h D A z) (V : Witness c d H K h D A w)
    (hp : p.Prime) (hc : Regular p c.val) (hd : Regular p d.val)
    (hz : Clean c.val d.val p s z) (hw : Clean c.val d.val p s w)
    (hs : Scaled p k W.entry) (ht : Scaled p k V.entry)
    (hm : k.first.Coprime k.second) (ha : Agree p i z w)
    (hmark : Marked c.val d.val p s k.first k.second z w)
    (hg : s+g ≤ i) (hj : g ≤ j)
    (hr : i < r → (gap k.first k.second).factorization p < s ∧
      r + (2 : ℕ).factorization p ≤ j)
    (he : Same (p^j) (principal p s k W) (principal p s k V)) :
    Compatible (p^g) k (W.entry.pair k) (V.entry.pair k) ∧
      (Patch.ratio k.first k.second (W.entry.pair k) =
        Patch.ratio k.first k.second (V.entry.pair k) → ResidueMatch (p^r) z w) := by
  rw [principal_eq W hp hz hs,principal_eq V hp hw ht] at he
  have hh := cancel_fixed hp hc hd hs he
  refine ⟨ratio_agrees hp hz hw hs ha hg (hh.down hj),fun hrat => ?_⟩
  rcases le_or_gt r i with hl | hl
  · exact match_of_agree fun _ => ha.down hl
  exact (psi_agrees hp hs ht hh hrat).recover hp hc hd hz hw hmark hm (hr hl).1
    (by omega) ha (hr hl).2

omit [NeZero q] in
theorem inactive {B : ℕ} (hb : 0 < B)
    {E : Points} {f : ℤ × ℤ → Entry} (h : ∀ z ∈ E, ∀ w ∈ E, Agree p i z w)
    (hg : g = 0) (hr : r ≤ i) : Encoded k (p^g) (p^r) B E f := by
  subst g
  rw [pow_zero]
  refine ⟨fun _ => ⟨0,hb⟩,fun z hz w hw _ => ?_⟩
  have hu (n : ℤ) : IsUnit (n : ZMod 1) :=
    (Subsingleton.elim (n : ZMod 1) 1).symm ▸ isUnit_one
  exact ⟨⟨hu _,hu _,Subsingleton.elim _ _⟩,fun _ =>
    match_of_agree fun _ => (h z hz w hw).down hr⟩

variable {E : Points} {f : ℤ × ℤ → Entry}

theorem packet_levels (p : ℕ) (P : Packet c d H K h D A a b E f k)
    {C : ℕ} (hC : 0 < C) :
    Levels (ord p q) (ord p a) (ord p b) (ord p h) (ord p k.X) (ord p k.Y)
      (ord p (excess q a k.X k.Y)) (ord p C) (ord p (precision q a b k.X k.Y C))
      (ord p (h * gain q k.X k.Y C)) := by
  have hq := NeZero.pos q
  have ha := Nat.pos_of_dvd_of_pos P.ordered.left hq
  have hb := Nat.pos_of_dvd_of_pos P.ordered.right hq
  have hh := Nat.pos_of_dvd_of_pos P.hd hq
  have hk := P.good
  exact ⟨ord_le p ((Nat.dvd_lcm_left _ _).trans P.start) hh,
    ord_le p ((Nat.dvd_lcm_right _ _).trans P.start) hh,
    ord_le p hk.lowX hk.posX,ord_le p hk.lowY hk.posY,ord_le p P.hd hq,
    ord_excess p hq ha hk.posX hk.posY hk.top,
    ord_precision p hq ha hb hk.posX hk.posY hC hk.top,
    ord_refined p hq hh hk.posX hk.posY hC⟩

omit [NeZero q] in
theorem packet_agreement (p : ℕ) (P : Packet c d H K h D A a b E f k)
    (hz : z ∈ E) (hw : w ∈ E) : Agree p (ord p h) z w :=
  given_agreement p (P.both z hz w hw).1 (P.both z hz w hw).2

omit [NeZero q] in
theorem local_units (P : Packet c d H K h D A a b E f k)
    (hp : p.Prime) (hu : 0 < ord p a ∨ 0 < ord p b) :
    Regular p (c.val : ℤ) ∧ Regular p (d.val : ℤ) := by
  rcases hu with ha | hb
  · exact ⟨regular_coeff hp ha P.ordered.ca,regular_coeff hp ha P.ordered.da⟩
  · exact ⟨regular_coeff hp hb P.ordered.cb,regular_coeff hp hb P.ordered.db⟩

end BoxMoments.Pairing.Local
