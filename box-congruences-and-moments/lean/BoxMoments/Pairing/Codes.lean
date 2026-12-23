module

public import BoxMoments.Pairing.Combine

/-!
# A finite local labelling criterion

Within a common degree and gcd group, the first implication gives
the reduced power quotient. After fixing that exact rational quotient,
the second implication says that the two input residues match.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

def ratioKey (k : Key) (f : ℤ × ℤ → Entry) (z : ℤ × ℤ) :=
  Patch.ratio k.first k.second ((f z).pair k)

def Relation (k : Key) (N r : ℕ) (f : ℤ × ℤ → Entry) (z w : ℤ × ℤ) :=
  Compatible N k ((f z).pair k) ((f w).pair k) ∧
    (ratioKey k f z = ratioKey k f w → ResidueMatch r z w)

def Encoded (k : Key) (N r B : ℕ) (E : Points) (f : ℤ × ℤ → Entry) : Prop :=
  ∃ l : ℤ × ℤ → Fin B, ∀ z ∈ E, ∀ w ∈ E, l z = l w → Relation k N r f z w

structure Packet {q : ℕ} (c d : ZMod q) (H K h D A a b : ℕ)
    (E : Points) (f : ℤ × ℤ → Entry) (k : Key) : Prop where
  full : Full c d
  ordered : Ordered c d a b
  hd : h ∣ q
  start : Nat.lcm a b ∣ h
  good : k.Good q a h H K D A
  realized : Realized c d H K h D A E f
  same : ∀ z ∈ E, (f z).key q = k
  units : ∀ z ∈ E, IsUnit (z.1 : ZMod q) ∧ IsUnit (z.2 : ZMod q)
  depth : ∀ z ∈ E, Pairing.depth (phase c d z) = a
  both : ∀ z ∈ E, ∀ w ∈ E, (h : ℤ) ∣ w.1-z.1 ∧ (h : ℤ) ∣ w.2-z.2

def LocalCodes : Prop :=
  ∀ D : ℕ, ∃ B C : ℕ, 0 < B ∧ 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (c d : ZMod q) (H K h A a b : ℕ) (E : Points)
      (f : ℤ × ℤ → Entry) (k : Key), Packet c d H K h D A a b E f k →
      ∀ p ∈ q.primeFactors,
        Encoded k (primary (precision q a b k.X k.Y C) p)
          (primary (h * gain q k.X k.Y C) p) B E f

variable {q h N r B H K D A a b : ℕ} {c d : ZMod q} {k : Key}
  {E : Points} {f : ℤ × ℤ → Entry} {x y : ℤ} {s t : Finset ℤ}

theorem global_codes (hq : 0 < q) (hn : N ∣ q) (hr : r ∣ q)
    (h : ∀ p ∈ q.primeFactors, Encoded k (primary N p) (primary r p) B E f) :
    ∃ l : ℤ × ℤ → (q.primeFactors → Fin B),
      (E.image l).card ≤ B^q.primeFactors.card ∧
        ∀ z ∈ E, ∀ w ∈ E, l z = l w → Relation k N r f z w := by
  have ht : ∀ p : q.primeFactors, Encoded k (primary N p) (primary r p) B E f :=
    fun p => h p p.property
  unfold Encoded at ht
  choose l hl using ht
  refine ⟨fun z p => l p z,(card_le_univ _).trans (by simp),?_⟩
  intro z hz w hw he
  have hp (p : ℕ) (hmem : p ∈ q.primeFactors) :=
    hl ⟨p,hmem⟩ z hz w hw (congrFun he ⟨p,hmem⟩)
  exact ⟨compatible_glue hq hn (fun p hm => (hp p hm).1),
    fun hrat => match_glue hq hr (fun p hm => (hp p hm).2 hrat)⟩

variable [NeZero q]

theorem key_good (st : State (units q x H) (units q y K) c d a b h s t E)
    (hf : Realized c d H K h D A E f) {z : ℤ × ℤ} (hz : z ∈ E) :
    ((f z).key q).Good q a h H K D A := by
  obtain ⟨W,he⟩ := hf _ hz
  rw [← he]
  exact W.good (NeZero.pos _) st.hd (mem_filter.mp (st.level hz)).2

def keyLabel (q : ℕ) (f : ℤ × ℤ → Entry) (z : ℤ × ℤ) := (f z).key q

theorem group_packet (hcd : Full c d) (ho : Ordered c d a b)
    (st : State (units q x H) (units q y K) c d a b h s t E)
    (hf : Realized c d H K h D A E f) (hk : k ∈ E.image (keyLabel q f)) :
    Packet c d H K h D A a b (fibre E (keyLabel q f) k) f k := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  refine ⟨hcd,ho,st.hd,st.initial,key_good st hf hz,
    fun _ he => hf _ (mem_filter.mp he).1,fun _ he => (mem_filter.mp he).2,
    ?_,fun _ he => (mem_filter.mp (st.level (mem_filter.mp he).1)).2,?_⟩
  · intro w hw
    obtain ⟨hu,hv⟩ := state_inputs st (mem_filter.mp hw).1
    exact ⟨(mem_units.mp hu).2,(mem_units.mp hv).2⟩
  · intro u hu v hv
    obtain ⟨hu,hv'⟩ := mem_product.mp (st.subset (mem_filter.mp hu).1)
    obtain ⟨hw,hz'⟩ := mem_product.mp (st.subset (mem_filter.mp hv).1)
    exact ⟨st.first _ hu _ hw,st.second _ hv' _ hz'⟩

end BoxMoments.Pairing
