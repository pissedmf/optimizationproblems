module

public import BoxMoments.Factors.Cut

/-!
# The frozen values at a finite block of the limit

Homogenize a single factor only in its own block. Other blocks can
escape while the projected value in this one stays fixed.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Factors.Family

open Poles

variable {k F ι J : Type*} [Field k] [Field F] [Algebra k F] (D : Family k F ι)

def homogeneous (i : ι) : MvPolynomial (Slots D.n) F :=
  ∑ l ∈ range (D.d i + 1), C ((D.P i).coeff l) * expression D.b i ^ l *
    X ⟨i,none⟩ ^ (D.d i - l)

theorem homogeneous_eq (y : Slots D.n → k) (x : Vector D.n k) (i : ι)
    (he : value D.b (num y) i = algebraMap k F (den y i) * value D.b x i) :
    atPoint y (D.homogeneous i) = den y i ^ D.d i • D.term x i := by
  rw [term,Polynomial.eval_eq_sum_range' (Nat.lt_succ_self (D.d i)),Algebra.smul_def,
    map_pow,mul_sum,homogeneous,map_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [map_mul,map_mul,map_pow,map_pow,expression_eval,he,mul_pow]
  simp only [atPoint,eval_C,eval_X,Function.comp_apply]
  change (D.P i).coeff l * ((algebraMap k F (den y i)) ^ l * value D.b x i ^ l) *
    (algebraMap k F (den y i)) ^ (D.d i - l) = _
  conv_rhs =>
    lhs
    rw [← Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hl)),pow_add]
  ring

variable [Fintype ι] {L : Submodule k F} {g : J → ι → F →ₗ[k] k}
    {y : Slots D.n → k}

theorem retain (h : Limit (D.fixed L g) y) (j : J) (i : ι) (hi : i ∉ escaping y) :
    g j i (D.term (affine y) i) = g j i (D.term D.initial i) := by
  let P := D.homogeneous i - X ⟨i,none⟩ ^ D.d i * C (D.term D.initial i)
  have he (z : Slots D.n → k) (x : Vector D.n k)
      (hz : value D.b (num z) i = algebraMap k F (den z i) * value D.b x i) :
      atPoint z P = den z i ^ D.d i • (D.term x i - D.term D.initial i) := by
    unfold P
    rw [map_sub,D.homogeneous_eq z x i hz,map_mul,map_pow,
      smul_sub,Algebra.smul_def,Algebra.smul_def,map_pow]
    simp [atPoint,den]
  have ht := h.subspace P (LinearMap.ker (g j i)) (by
    intro x hx s
    rw [he (scaled x s) x (value_smul D.b x s i),LinearMap.mem_ker,map_smul,map_sub,hx.2 j i,
      sub_self,smul_zero])
  have hn : den y i ≠ 0 := fun h0 => hi (mem_escaping.mpr h0)
  have hm : value D.b (num y) i = algebraMap k F (den y i) * value D.b (affine y) i := by
    have ha := (map_ne_zero_iff _ (algebraMap k F).injective).mpr hn
    unfold affine
    rw [value_smul D.b (num y) (fun a => (den y a)⁻¹),map_inv₀,mul_inv_cancel_left₀ ha]
  rw [he y _ hm,LinearMap.mem_ker,map_smul,map_sub,smul_eq_mul] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hn))

end BoxMoments.Factors.Family
