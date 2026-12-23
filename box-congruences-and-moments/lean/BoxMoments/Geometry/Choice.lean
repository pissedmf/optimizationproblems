module

public import BoxMoments.Geometry.Fibre
public import BoxMoments.Geometry.Gap

/-!
# Bounded integral lifts of coefficient residues
-/

@[expose] public section

noncomputable section

open Filter Finset

namespace BoxMoments.Geometry

open Asymptotic Support

variable {ι κ L J : Type*} {S : Scale} {b : ℕ}

structure Coefficients (S : Scale) (κ : Type*) (b : ℕ) where
  q : ℕ → ℕ
  v : ∀ i, κ → ZMod (q i)
  size : ∀ᶠ i in U, 0 < q i ∧ q i ≤ S.N i ^ b

namespace Coefficients

variable (D : Coefficients S κ b)

def modulus : S.source :=
  ⟨fun i => D.q i,_,rfl,b,D.size.mono fun i hi => by
    change (D.q i : ℤ).natAbs ≤ _
    simpa only [Int.natAbs_natCast] using hi.2⟩

theorem nonzero : S.reduce D.modulus ≠ 0 :=
  Scale.reduce_ne.mpr (D.size.mono fun _ hi => by
    change ((_ : ℕ) : ℤ) ≠ 0
    exact_mod_cast hi.1.ne')

theorem rep_bound (j : κ) : ∀ᶠ i in U, (D.v i j).val ≤ S.N i^b := by
  filter_upwards [D.size] with i hi
  have : NeZero (D.q i) := ⟨hi.1.ne'⟩
  exact (ZMod.val_lt _).le.trans hi.2

def rep (j : κ) : S.source :=
  ⟨fun i => (D.v i j).val,_,rfl,b,(D.rep_bound j).mono fun i hi => by
    change ((D.v i j).val : ℤ).natAbs ≤ _
    simpa only [Int.natAbs_natCast] using hi⟩

def lifted (k : κ → ℕ) (i : ℕ) (j : κ) : ℤ :=
  S.read i (D.rep j) + (k j : ℤ) * S.read i D.modulus

variable [Fintype κ]

theorem bounded (k : κ → ℕ) :
    ∀ᶠ i in U, (∀ j, (D.lifted k i j : ZMod (D.q i)) = D.v i j) ∧
      ∀ j, (D.lifted k i j).natAbs ≤ S.N i ^ (b+1) := by
  have h : ∀ᶠ i in U, ∀ j, k j + 1 ≤ S.N i := eventually_all.mpr fun j => S.eventually _
  filter_upwards [D.size,h,eventually_all.mpr D.rep_bound] with i hi hk hh
  have : NeZero (D.q i) := ⟨hi.1.ne'⟩
  constructor
  · intro j
    change (((((D.v i j).val : ℤ) + (k j : ℤ) * D.q i) : ℤ) : ZMod (D.q i)) = _
    simp
  · intro j
    change (((D.v i j).val : ℤ) + (k j : ℤ) * D.q i).natAbs ≤ _
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ']
    apply le_trans _ (Nat.mul_le_mul_right _ (hk j))
    rw [add_mul,one_mul,add_comm _ (S.N i ^ b)]
    exact Nat.add_le_add (hh j) (Nat.mul_le_mul_left _ hi.2)

end Coefficients

variable [Fintype ι] [Fintype κ] [Fintype L] [Fintype J]
variable {E T : Sites ι} {h : Bounded S E} {t β σ : ℝ}

structure Retained (S : Scale) (ι : Type*) [Fintype ι] (σ : ℝ) where
  T : Sites ι
  V : Fibre S ι
  E : Sites ι
  bound : Bounded S E
  t : ℝ
  β : ℝ
  stable : Stable S bound.reading T t β
  positive : 0 < σ
  margin : Fintype.card ι * σ < β
  matchIdeal : V.ideal = bound.reading.relations T
  onFibre : ∀ᶠ i in U, ∀ x ∈ T i, V.contains i x

theorem Retained.sample (R : Retained S ι σ) (D : Coefficients S κ b)
    (B : Tests ι κ L) (O : Opens R.V J κ) :
    ∀ᶠ i in U, ∃ p x c, Admissible O B i p x c ∧
      (S.N i : ℝ)^σ < p ∧ (∀ j, x j ∈ R.T i) ∧
      (∀ j, (c j : ZMod (D.q i)) = D.v i j) ∧ ∀ j, (c j).natAbs ≤ S.N i^(b+1) := by
  have hc := O.chart_ne
  have ho := O.tuple_ne
  rw [R.matchIdeal] at hc ho
  obtain ⟨k,hk⟩ := R.stable.choose R.positive R.margin D.modulus D.nonzero D.rep
    O.chart hc B O.tuple ho
  filter_upwards [hk,D.bounded k,R.onFibre] with i hi hh he
  obtain ⟨p,x,hx⟩ := hi
  exact ⟨p,x,D.lifted k i,⟨hx.prime,fun j => he _ (hx.sites j),hx.distinct,hx.same,hx.chart,
    hx.clean,hx.allowed⟩,hx.large,hx.sites,hh.1,hh.2⟩

theorem obtain_support (h : Bounded S E) {α : ℝ} (ha : 0 < α)
    (hm : Many S α E) (hn : 0 < Fintype.card ι) :
    ∃ R : Retained S ι (α/(2*Fintype.card ι^2)), Within R.T E := by
  obtain ⟨t,T,ht,hgap⟩ := room h.reading ha hm hn
  obtain ⟨V,hV,he⟩ := Fibre.extract ht (by positivity)
  exact ⟨⟨T,V,E,h,t,_,ht,by positivity,hgap,hV,he⟩,ht.subset⟩

end BoxMoments.Geometry
