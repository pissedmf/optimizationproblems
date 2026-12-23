module

public import BoxMoments.Analysis.Cosets

/-!
# Splitting a tuple into complementary groups

The group supports remain indexed by their original inputs. Taking
absolute values before contraction permits arbitrary restrictions on
the tuples satisfying the subgroup condition.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι α G H : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup G]

def restrict {R : Type*} (J : Finset ι) (x : ι → R) : ↥J → R := fun i => x i.val

def splitAt (J : Finset ι) (x : ι → α) := (restrict J x,restrict Jᶜ x)

theorem split_inj (J : Finset ι) : Function.Injective (splitAt (α := α) J) := by
  intro x y h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  funext i
  by_cases hi : i ∈ J
  · exact congrFun h₁ ⟨i,hi⟩
  · exact congrFun h₂ ⟨i,mem_compl.mpr hi⟩

theorem restrict_mem (J : Finset ι) {s : ι → Finset α} {x : ι → α} (hx : x ∈ box s) :
    restrict J x ∈ box (restrict J s) := mem_box.mpr fun i => mem_box.mp hx i.val

theorem tensor_split (J : Finset ι) (w : ι → α → ℂ) (x : ι → α) :
    tensor w x = tensor (restrict J w) (restrict J x) * tensor (restrict Jᶜ w) (restrict Jᶜ x) := by
  rw [tensor,← prod_mul_prod_compl J,prod_subtype J (fun _ => Iff.rfl),
    prod_subtype Jᶜ (fun _ => Iff.rfl)]
  rfl

def subsum (z : ι → α → G) (J : Finset ι) (x : ι → α) := ∑ i ∈ J, z i (x i)

def event (z : ι → α → G) (J : Finset ι) (x : ↥J → α) := ∑ i, z i.val (x i)

omit [Fintype ι] [DecidableEq ι] in
theorem event_restrict (z : ι → α → G) (J : Finset ι) (x : ι → α) :
    event z J (restrict J x) = subsum z J x :=
  (sum_subtype J (fun _ => Iff.rfl) (fun i => z i (x i))).symm

theorem event_split (z : ι → α → G) (J : Finset ι) (x : ι → α) :
    (∑ i, z i (x i)) = event z J (restrict J x) + event z Jᶜ (restrict Jᶜ x) := by
  rw [event_restrict,event_restrict]
  exact (sum_add_sum_compl J _).symm

variable [DecidableEq α] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H]

theorem coset_profile {E : Finset (ι → α)} {s : ι → Finset α}
    (he : E ⊆ box s) (z : ι → α → G) (w : ι → α → ℂ) (J : Finset ι)
    (f : G →+ H) (hf : ∀ x ∈ E, f (subsum z J x) = 0) :
    mass univ (profile E (fun x => ∑ i, z i (x i)) (absolute (tensor w))) ≤
      mass univ (profile (box (restrict J s)) (event z J) (absolute (tensor (restrict J w)))) *
      mass univ (profile (box (restrict Jᶜ s)) (fun b => f (event z Jᶜ b))
        (absolute (tensor (restrict Jᶜ w)))) := by
  let S := (univ : Finset G).filter fun y => f y = 0
  let V := profile (box (restrict J s)) (event z J) (absolute (tensor (restrict J w)))
  let U := tensor (restrict Jᶜ w)
  let T := box (restrict Jᶜ s)
  let a := translateSum (event z Jᶜ)
  have hs : E.image (fun x => (event z J (splitAt J x).1,(splitAt J x).2)) ⊆ S ×ˢ T := by
    intro e hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,restrict_mem _ (he hx)⟩
    change f (event z J (restrict J x)) = 0
    rw [event_restrict,hf x hx]
  have hu : profNorm E (fun x => ∑ i, z i (x i)) (tensor w) ≤
      profNorm (S ×ˢ T) a (pairWeight V U) := by
    refine le_trans (contract_left (g := splitAt J) (event z J) (split_inj _).injOn
      (fun _ hx => restrict_mem J (he hx)) ?_ (fun x _ => tensor_split J w x))
      (profNorm_mono a (pairWeight V U) hs)
    exact fun x _ => event_split z J x
  have hh := pow_le_pow_left₀ (profNorm_nonneg _ _ _) hu 2
  rw [profNorm,profNorm,twoNorm_sq,twoNorm_sq] at hh
  exact hh.trans (convolution_bound _ (fun _ hx => (mem_filter.mp hx).2) V U)

end BoxMoments
