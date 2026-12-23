module

public import BoxMoments.Pairing.Readings
public import BoxMoments.Arithmetic.Conductor
public import Mathlib.NumberTheory.Divisors

/-!
# Two depths and their residue matches

Recording the gcd with the whole modulus stores the truncated valuation
at every prime. The first gcd gives parallel matches and the second gives
crossed matches. The proof uses only projections of the phase values.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q a b : ℕ} [NeZero q]

def depth (t : ZMod q) := Nat.gcd q t.val

def red (d : ℕ) (t : ZMod q) : ZMod d := t.val

theorem red_eq (h : a ∣ q) (t : ZMod q) : red a t = ZMod.castHom h _ t :=
  ZMod.cast_eq_val _ |>.symm

omit [NeZero q] in
theorem depth_dvd (t : ZMod q) : depth t ∣ q := Nat.gcd_dvd_left _ _

theorem depth_pos (t : ZMod q) : 0 < depth t :=
  Nat.pos_of_dvd_of_pos (depth_dvd t) (NeZero.pos _)

theorem depth_mem (t : ZMod q) : depth t ∈ q.divisors :=
  Nat.mem_divisors.mpr ⟨depth_dvd t,NeZero.ne _⟩

omit [NeZero q] in
theorem red_zero {t : ZMod q} (h : a ∣ depth t) : red a t = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (h.trans (Nat.gcd_dvd_right _ _))

theorem match_add {s t : ZMod q} (h : a ∣ depth (s + t)) :
    red a s = -red a t := by
  have hd := h.trans (depth_dvd _)
  have hz := red_zero h
  rw [red_eq hd,map_add] at hz
  rw [red_eq hd,red_eq hd]
  exact eq_neg_of_add_eq_zero_left hz

theorem match_sub {s t : ZMod q} (h : a ∣ depth (s - t)) :
    red a s = red a t := by
  have hd := h.trans (depth_dvd _)
  have hz := red_zero h
  rw [red_eq hd,map_sub] at hz
  rw [red_eq hd,red_eq hd]
  exact sub_eq_zero.mp hz

variable {α β : Type*} (z : α → ZMod q) (u : β → ZMod q)

def firstLabel (a b : ℕ) (x : α) := (red a (z x), red b (z x))

def secondLabel (a b : ℕ) (y : β) := (-red a (u y), red b (u y))

def depths (e : Quad α β) := (depth (target z u e.1), depth (target z (-u) (dual e).1))

def onLevel (s : Finset α) (t : Finset β) (a : ℕ) :=
  (s ×ˢ t).filter (fun x => depth (target z u x) = a)

def cell (s : Finset α) (t : Finset β) (a b : ℕ) :=
  fibre (equalPairs (s ×ˢ t) (target z u)) (depths z u) (a,b)

variable {z u} {s : Finset α} {t : Finset β} {e : Quad α β}

omit [NeZero q] in
theorem mem_cell :
    e ∈ cell z u s t a b ↔
      ((e.1.1 ∈ s ∧ e.1.2 ∈ t) ∧ (e.2.1 ∈ s ∧ e.2.2 ∈ t)) ∧
      target z u e.1 = target z u e.2 ∧
      depth (target z u e.1) = a ∧ depth (target z (-u) (dual e).1) = b := by
  simp only [cell,fibre,mem_filter,mem_equalPairs,mem_product,depths,Prod.mk.injEq,and_assoc]

omit [NeZero q] in
theorem cell_swap (he : e ∈ cell z u s t a b) : dual e ∈ cell z (-u) s t b a := by
  obtain ⟨⟨⟨hx,hy⟩,⟨hx',hy'⟩⟩,ht,ha,hb⟩ := mem_cell.mp he
  exact mem_cell.mpr ⟨⟨⟨hx,hy'⟩,⟨hx',hy⟩⟩,(swap z u e).mp ht,hb,by rw [neg_neg]; exact ha⟩

omit [NeZero q] in
theorem cell_subset : cell z u s t a b ⊆ equalPairs (onLevel z u s t a) (target z u) := by
  intro e he
  obtain ⟨⟨hx,hy⟩,ht,ha,_⟩ := mem_cell.mp he
  exact mem_equalPairs.mpr ⟨⟨mem_filter.mpr ⟨mem_product.mpr hx,ha⟩,
    mem_filter.mpr ⟨mem_product.mpr hy,by rwa [← ht]⟩⟩,ht⟩

/-- Exchange the two minus labels, leaving both plus labels in place. -/
def exchange {ι κ : Type*} (x : (ι × κ) × (ι × κ)) := ((x.1.1,x.2.2),(x.2.1,x.1.2))

theorem cell_labels (he : e ∈ cell z u s t a b) :
    left (firstLabel z a b) e = exchange (right (secondLabel u a b) e) := by
  obtain ⟨_,ht,ha,hb⟩ := mem_cell.mp he
  have ha' : depth (target z u e.2) = a := by rwa [← ht]
  have hb' : depth (target z (-u) (dual e).2) = b := by rwa [← (swap z u e).mp ht]
  simp only [target,dual,Pi.neg_apply,← sub_eq_add_neg] at ha ha' hb hb'
  exact Prod.ext (Prod.ext (match_add ha.symm.dvd) (match_sub hb.symm.dvd))
    (Prod.ext (match_add ha'.symm.dvd) (match_sub hb'.symm.dvd))

theorem cell_matched : Matched (cell z u s t a b) (firstLabel z a b) (secondLabel u a b) := by
  intro e he e' he'
  rw [cell_labels he,cell_labels he']
  exact (show Function.Involutive exchange from fun _ => rfl).injective.eq_iff

end BoxMoments.Pairing
