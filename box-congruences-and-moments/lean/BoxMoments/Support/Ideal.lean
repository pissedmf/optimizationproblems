module

public import BoxMoments.Support.Many
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field

/-!
# Prime support of a large set

Pass to a subset with maximal ideal of vanishing equations at the
specified cardinality scale. The binary partition argument makes the
ideal prime. Two distinct internal points show that its height is
strictly smaller than the number of coordinates.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.Support

open Asymptotic

variable {A ι K : Type*} [Field K]

/-- Coordinates of a family of sites in a field. Polynomial zero tests
on the coordinates must be represented by tests at finite indices. -/
structure Reading (E : GroupOf A) (ι K : Type*) [Field K] where
  value : (ℕ → A) → ι → K
  separates : ∀ x y, On x E → On y E → (∀ᶠ i in U, x i ≠ y i) → value x ≠ value y
  localize : ∀ f : MvPolynomial ι K, ∃ P : ℕ → A → Prop, ∀ x, On x E →
    (eval (value x) f = 0 ↔ ∀ᶠ i in U, P i (x i))

namespace Reading

variable {E T V : GroupOf A} (R : Reading E ι K)
variable {S : Scale} {t : ℝ}

/-- Ideal of equations satisfied by every internal point. -/
def relations (T : GroupOf A) : Ideal (MvPolynomial ι K) where
  carrier := {f | ∀ x, On x T → eval (R.value x) f = 0}
  zero_mem' := by intro x _; rw [map_zero]
  add_mem' := by
    intro f g hf hg x hx
    rw [map_add,hf x hx,hg x hx,zero_add]
  smul_mem' := by
    intro a f hf x hx
    rw [smul_eq_mul,map_mul,hf x hx,mul_zero]

theorem reverse (h : Within V T) : R.relations T ≤ R.relations V :=
  fun _ hf x hx => hf x (hx.mono h)

variable [Nonempty A] [Fintype ι]

theorem prime_piece (h : Many S t T) (he : Within T E) :
    ∃ V, Within V T ∧ Many S t V ∧ (R.relations V).IsPrime := by
  classical
  let J : Set (Ideal (MvPolynomial ι K)) := {I | ∃ V, Within V T ∧ Many S t V ∧ R.relations V = I}
  have wf : WellFounded ((· > ·) : Ideal (MvPolynomial ι K) → _ → Prop) :=
    IsNoetherian.wf (inferInstance : IsNoetherianRing (MvPolynomial ι K))
  obtain ⟨_,⟨V,hv,hm,rfl⟩,hb⟩ := wf.has_min J ⟨_,T,.refl _,h,rfl⟩
  have keep {W : GroupOf A} (hw : Within W V) (hw' : Many S t W) :
      R.relations W ≤ R.relations V := by
    by_contra hh
    exact hb _ ⟨W,hw.trans hv,hw',rfl⟩ (lt_of_le_not_ge (R.reverse hw) hh)
  refine ⟨V,hv,hm,Ideal.isPrime_iff.mpr ⟨?_,?_⟩⟩
  · obtain ⟨x,hx⟩ := hm.site
    exact (Ideal.ne_top_iff_one _).mpr fun hu => one_ne_zero ((map_one _).symm.trans (hu x hx))
  intro f g hfg
  obtain ⟨P,hP⟩ := R.localize f
  rcases hm.partition P with hh|hh
  · left
    refine keep (Eventually.of_forall fun _ => filter_subset _ _) hh ?_
    intro x hx
    have hy : On x V := hx.mono (Eventually.of_forall fun _ => filter_subset _ _)
    exact (hP _ (hy.mono (hv.trans he))).mpr (Eventually.mono hx fun _ hi => (mem_filter.mp hi).2)
  · right
    refine keep (Eventually.of_forall fun _ => filter_subset _ _) hh ?_
    intro x hx
    have hy : On x V := hx.mono (Eventually.of_forall fun _ => filter_subset _ _)
    have hz := hfg x hy
    rw [map_mul] at hz
    refine (mul_eq_zero.mp hz).resolve_left ?_
    intro hf
    obtain ⟨i,hi,hj⟩ := (hx.and ((hP _ (hy.mono (hv.trans he))).mp hf)).exists
    exact (mem_filter.mp hi).2 hj

theorem dim_bound (h : Many S t T) (ht : 0 ≤ t) (he : Within T E)
    (hp : (R.relations T).IsPrime) {k : ℕ} (hk : k ≤ (R.relations T).height) :
    k < Fintype.card ι := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h.two ht
  let I := RingHom.ker (eval (R.value x))
  have : I.IsPrime := RingHom.ker_isPrime _
  have hi : R.relations T < I := by
    refine lt_of_le_not_ge (fun _ hf => RingHom.mem_ker.mpr (hf x hx)) ?_
    intro hle
    apply R.separates x y (hx.mono he) (hy.mono he) hxy
    funext i
    have hm : X i - C (R.value x i) ∈ I := RingHom.mem_ker.mpr (by simp)
    have eq := hle hm y hy
    simpa using (sub_eq_zero.mp (by simpa using eq : R.value y i - R.value x i = 0)).symm
  have ha := (add_le_add_left hk 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hi)
  have hd : (I.height : WithBot ℕ∞) ≤ (↑(Fintype.card ι : ℕ∞) : WithBot ℕ∞) := by
    simpa only [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
      zero_add,ENat.card_eq_coe_fintype_card] using (Ideal.height_le_ringKrullDim_of_isPrime (I := I))
  have hb : I.height ≤ (Fintype.card ι : ℕ∞) := WithBot.coe_le_coe.mp hd
  exact_mod_cast ha.trans hb

end Reading

end BoxMoments.Support
