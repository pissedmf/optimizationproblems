module

public import BoxMoments.Local.Branch

/-!
# One alphabet for the principal label and all residue ranks
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Pairing.Local

def size (D B : ℕ) := Fintype.card (Fin B × Mark D)

theorem size_pos {B : ℕ} (D : ℕ) (hB : 0 < B) : 0 < size D B := by
  have : NeZero B := ⟨hB.ne'⟩
  exact Fintype.card_pos

variable {q p H K h D A a b g r j B : ℕ} [NeZero q] {c d : ZMod q}
  {k : Key} {E : Points} {f : ℤ × ℤ → Entry}

def GoodLabel (p s u v i ℓ j : ℕ) (k : Key) (l : ℤ[X] → ℤ[X] → Fin B) :=
  ∀ P Q P' Q' : ℤ[X],
    Conditions p k.m k.n (s+u) (s+v) (s+i) (s+ℓ) P Q →
    Conditions p k.m k.n (s+u) (s+v) (s+i) (s+ℓ) P' Q' →
    l P Q = l P' Q' → Same (p^j)
      (leading p (s+u) (s+v) k.first k.second P Q)
      (leading p (s+u) (s+v) k.first k.second P' Q')

theorem active_code (P : Packet c d H K h D A a b E f k)
    (hp : p.Prime) (hpq : p ∣ q) {t : ℕ}
    (ha : Active (ord p q) (ord p a) (ord p b) (ord p h) (ord p k.X) (ord p k.Y) t g r)
    (hj : g ≤ j) (hr : ord p h < r →
      (gap k.first k.second).factorization p < ord p a ∧ r + (2 : ℕ).factorization p ≤ j)
    {l : ℤ[X] → ℤ[X] → Fin B}
    (hl : GoodLabel p (ord p a) (ord p k.X) (ord p k.Y) (ord p h) (ord p q) j k l)
    (hB : 0 < B) : Encoded k (p^g) (p^r) (size D B) E f := by
  classical
  obtain ⟨hc,hd⟩ := local_units P hp ha.tied
  obtain ⟨hm,hu,hv⟩ := P.good.powers
  obtain ⟨mark,hmark⟩ := marks c.val d.val (ord p a) hp hu hv
  have hh (z) (hz : z ∈ E) := P.realized z hz
  choose W hw using hh
  let score := fun z => if hz : z ∈ E then l (F (W z hz)) (G (W z hz)) else ⟨0,hB⟩
  let enc := Fintype.equivFin (Fin B × Mark D)
  refine ⟨fun z => enc (score z,mark z),?_⟩
  intro z hz w hwe he
  have heq := enc.injective he
  have hsc : score z = score w := congrArg Prod.fst heq
  have hmk := hmark _ _ (congrArg Prod.snd heq : mark z = mark w)
  unfold score at hsc
  rw [dite_eq_left hz,dite_eq_left hwe] at hsc
  have hkey (x) (hx : x ∈ E) : (W x hx).entry.key q = k := by
    rw [hw]; exact P.same _ hx
  have hclean (x) (hx : x ∈ E) : Clean c.val d.val p (ord p a) x :=
    input_clean hp hpq (P.units _ hx).1 (P.units _ hx).2
      (congrArg (ord p) (P.depth _ hx)) ha.proper
  have hs (x) (hx : x ∈ E) := scaling hp (NeZero.pos q) (hkey x hx) ha.first ha.second
  have hvalid (x) (hx : x ∈ E) := normalized (W x hx) hp hc hd (P.units _ hx).1
    (P.units _ hx).2 (hclean _ hx) (hkey _ hx) (hs _ hx)
  have he' := hl _ _ _ _ (hvalid _ hz) (hvalid _ hwe) hsc
  have hres := branch (W z hz) (W w hwe) hp hc hd (hclean _ hz) (hclean _ hwe)
    (hs _ hz) (hs _ hwe) hm (packet_agreement p P hz hwe) hmk ha.known hj hr he'
  rw [hw,hw] at hres
  exact hres

end BoxMoments.Pairing.Local
