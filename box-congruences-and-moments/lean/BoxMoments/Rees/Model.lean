module

public import BoxMoments.Rees.Generators

/-!
# The finite coefficient algebra for a pair of polynomials

The inverse monomials record the three factors u, v and w. The
positive monomials multiply generators of the corresponding ideals.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Rees

open Pairing.Local.Ratio Filtration Generate

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {m n b c : ℕ} {F G : R[X]}

def book (m n b c : ℕ) (F G : R[X]) : Filtration R :=
  ⟨changes F ⊔ changes G,changes (F*G),pairIdeal (topPair m n b c F G),F.coeff 0 * G.coeff 0⟩

theorem generators [CharZero K] [Algebra ℚ K] (m n b c : ℕ) (F G : R[X])
    (ha : algebraMap R K (F.coeff 0 * G.coeff 0) ≠ 0) :
    ∃ S : Sub K, Algebra.FiniteType ℚ S ∧ (∀ z ∈ S, (book m n b c F G).Good z) ∧
      tag K (-first) ∈ S ∧ tag K (-second) ∈ S ∧ tag K (-third) ∈ S ∧
      AddMonoidAlgebra.single 0 (algebraMap R K (F.coeff 0 * G.coeff 0))⁻¹ ∈ S ∧
      tag K third * embed R K (topPair m n b c F G).1 ∈ S ∧
      tag K third * embed R K (topPair m n b c F G).2 ∈ S ∧
      Divisible F first S ∧ Divisible G first S ∧ Divisible (F*G) second S ∧
      (∃ f : S[X], f.map S.val.toRingHom = F.map (embed R K)) ∧
      (∃ g : S[X], g.map S.val.toRingHom = G.map (embed R K)) := by
  let B := book m n b c F G
  have h₁ : B.level first = changes F ⊔ changes G := by simp [B,book,level,first]
  have h₂ : B.level second = changes (F*G) := by simp [B,book,level,second]
  have h₃ : B.level third = pairIdeal (topPair m n b c F G) := by simp [B,book,level,third]
  apply run
  refine (single (Good.negative B (show 0 ≤ first by decide))).and ?_
  refine (single (Good.negative B (show 0 ≤ second by decide))).and ?_
  refine (single (Good.negative B (show 0 ≤ third by decide))).and ?_
  refine (single (Good.reciprocal B ha)).and ?_
  refine (single (Good.tagged (B := B) (d := third) (x := (topPair m n b c F G).1)
    (by rw [h₃]; exact Ideal.subset_span (by simp)))).and ?_
  refine (single (Good.tagged (B := B) (d := third) (x := (topPair m n b c F G).2)
    (by rw [h₃]; exact Ideal.subset_span (by simp)))).and ?_
  refine (positive F (B := B) (d := first) (by rw [h₁]; exact le_sup_left)).and ?_
  refine (positive G (B := B) (d := first) (by rw [h₁]; exact le_sup_right)).and ?_
  refine (positive (F*G) (B := B) (d := second) h₂.ge).and ?_
  exact (polynomial B F).and (polynomial B G)

section
variable [Algebra ℚ K] {S : Sub K} {f g : S[X]}

theorem coeff_eq (hf : f.map S.val.toRingHom = F.map (embed R K)) (i : ℕ) :
    S.val.toRingHom (f.coeff i) = embed R K (F.coeff i) := by
  rw [← coeff_map,hf,coeff_map]

theorem units (ha : algebraMap R K (F.coeff 0 * G.coeff 0) ≠ 0)
    (hinv : AddMonoidAlgebra.single 0 (algebraMap R K (F.coeff 0 * G.coeff 0))⁻¹ ∈ S)
    (hf : f.map S.val.toRingHom = F.map (embed R K))
    (hg : g.map S.val.toRingHom = G.map (embed R K)) :
    IsUnit (f.coeff 0) ∧ IsUnit (g.coeff 0) := by
  rw [← IsUnit.mul_iff,isUnit_iff_exists_inv]
  refine ⟨⟨_,hinv⟩,Subtype.val_injective ?_⟩
  change S.val.toRingHom (f.coeff 0 * g.coeff 0) * AddMonoidAlgebra.single 0
    (algebraMap R K (F.coeff 0 * G.coeff 0))⁻¹ = 1
  rw [_root_.map_mul,coeff_eq hf,coeff_eq hg,← _root_.map_mul,embed_apply,
    AddMonoidAlgebra.single_mul_single,mul_inv_cancel₀ ha,zero_add,AddMonoidAlgebra.one_def]

theorem high {d : Index} (h : Divisible F d S) (hu : tag K (-d) ∈ S)
    (hf : f.map S.val.toRingHom = F.map (embed R K)) :
    High (⟨_,hu⟩ : S) f := by
  intro i hi
  refine ⟨⟨_,h i hi⟩,Subtype.val_injective ?_⟩
  change S.val.toRingHom (f.coeff i) = tag K (-d) * (tag K d * embed R K (F.coeff i))
  rw [coeff_eq hf,← mul_assoc,tag_inverse,one_mul]

end

end BoxMoments.Rees
