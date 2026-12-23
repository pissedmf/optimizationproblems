module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The field of sequences of logarithmic height

The modulus varies along a fixed free ultrafilter. A fraction belongs to
the coefficient field when its numerator and denominator have polynomial
size in this modulus. The surrounding field also permits sequences of
algebraic numbers of unrestricted height.
-/

@[expose] public section

noncomputable section

open Filter

namespace BoxMoments.Asymptotic

abbrev U := hyperfilter ℕ

abbrev Geo := AlgebraicClosure ℚ

abbrev Ambient := Germ (U : Filter ℕ) Geo

abbrev takeLimit : (ℕ → Geo) →+* Ambient := Germ.coeRingHom (R := Geo) (U : Filter ℕ)

theorem limit_eq {f g : ℕ → Geo} : takeLimit f = takeLimit g ↔ ∀ᶠ i in U, f i = g i :=
  Germ.coe_eq (l := (U : Filter ℕ)) (f := f) (g := g)

theorem limit_zero {f : ℕ → Geo} : takeLimit f = 0 ↔ ∀ᶠ i in U, f i = 0 :=
  limit_eq (f := f) (g := 0)

theorem limit_ne {f : ℕ → Geo} : takeLimit f ≠ 0 ↔ ∀ᶠ i in U, f i ≠ 0 := by
  rw [Ne,limit_zero]
  push Not
  rfl

instance : CharZero Ambient where
  cast_injective := by
    intro a b h
    have he : takeLimit (a : ℕ → Geo) = takeLimit (b : ℕ → Geo) := by simpa using h
    obtain ⟨i,hi⟩ := (limit_eq.mp he).exists
    exact_mod_cast (show (a : Geo) = b from hi)

structure Scale where
  N : ℕ → ℕ
  large : ∀ i, 2 ≤ N i
  growth : ∀ i, i ≤ N i

namespace Scale

variable (S : Scale)

theorem eventually (n : ℕ) : ∀ᶠ i in U, n ≤ S.N i :=
  ((eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono fun i h =>
    h.trans (S.growth i)

def Small (x : Ambient) : Prop :=
  ∃ f : ℕ → ℤ, takeLimit (fun i => (f i : Geo)) = x ∧
    ∃ a : ℕ, ∀ᶠ i in U, (f i).natAbs ≤ S.N i ^ a

variable {S} {x y : Ambient}

theorem Small.constant (c : ℤ) : S.Small c := by
  refine ⟨fun _ => c,?_,1,?_⟩
  · exact _root_.map_intCast takeLimit c
  · simpa only [pow_one] using S.eventually c.natAbs

theorem Small.zero : S.Small 0 := by simpa using (constant (S := S) 0)
theorem Small.one : S.Small 1 := by simpa using (constant (S := S) 1)

theorem Small.neg (h : S.Small x) : S.Small (-x) := by
  obtain ⟨f,rfl,a,ha⟩ := h
  refine ⟨fun i => -f i,?_,a,by simpa using ha⟩
  rw [← _root_.map_neg]
  apply limit_eq.mpr
  exact Eventually.of_forall fun i => Int.cast_neg _

theorem Small.mul (h : S.Small x) (k : S.Small y) : S.Small (x*y) := by
  obtain ⟨f,rfl,a,ha⟩ := h
  obtain ⟨g,rfl,b,hb⟩ := k
  refine ⟨fun i => f i * g i,?_,a+b,?_⟩
  · rw [← _root_.map_mul]
    exact limit_eq.mpr (Eventually.of_forall fun i => Int.cast_mul _ _)
  · filter_upwards [ha,hb] with i hf hg
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul hf hg

theorem Small.add (h : S.Small x) (k : S.Small y) : S.Small (x+y) := by
  obtain ⟨f,rfl,a,ha⟩ := h
  obtain ⟨g,rfl,b,hb⟩ := k
  refine ⟨fun i => f i + g i,?_,max a b+1,?_⟩
  · rw [← _root_.map_add]
    exact limit_eq.mpr (Eventually.of_forall fun i => Int.cast_add _ _)
  · filter_upwards [ha,hb] with i hf hg
    have hn : 0 < S.N i := Nat.lt_trans Nat.one_pos (S.large i)
    rw [pow_succ]
    apply (Int.natAbs_add_le ..).trans
    have ha' := hf.trans (Nat.pow_le_pow_right hn (le_max_left a b))
    have hb' := hg.trans (Nat.pow_le_pow_right hn (le_max_right a b))
    exact (Nat.add_le_add ha' hb').trans (by
      rw [← mul_two]
      exact Nat.mul_le_mul_left _ (S.large i))

def ground (S : Scale) : Subfield Ambient where
  carrier := {x | ∃ d, S.Small d ∧ d ≠ 0 ∧ S.Small (d*x)}
  zero_mem' := ⟨1,.one,one_ne_zero,by rw [mul_zero]; exact .zero⟩
  one_mem' := ⟨1,.one,one_ne_zero,by rw [mul_one]; exact .one⟩
  neg_mem' := by
    rintro x ⟨d,hd,hn,he⟩
    exact ⟨d,hd,hn,by rw [mul_neg]; exact he.neg⟩
  inv_mem' := by
    rintro x ⟨d,hd,hn,he⟩
    by_cases hx : x = 0
    · exact ⟨d,hd,hn,by rw [hx,inv_zero,mul_zero]; exact .zero⟩
    exact ⟨d*x,he,mul_ne_zero hn hx,by rw [mul_inv_cancel_right₀ hx]; exact hd⟩
  add_mem' := by
    rintro x y ⟨d,hd,hn,he⟩ ⟨c,hc,hp,hf⟩
    refine ⟨d*c,hd.mul hc,mul_ne_zero hn hp,?_⟩
    rw [show d*c*(x+y) = d*x*c+c*y*d by ring]
    exact (he.mul hc).add (hf.mul hd)
  mul_mem' := by
    rintro x y ⟨d,hd,hn,he⟩ ⟨c,hc,hp,hf⟩
    refine ⟨d*c,hd.mul hc,mul_ne_zero hn hp,?_⟩
    rw [mul_mul_mul_comm]
    exact he.mul hf

theorem Small.mem (h : S.Small x) : x ∈ S.ground := ⟨1,.one,one_ne_zero,by rwa [one_mul]⟩

end Scale

end BoxMoments.Asymptotic
