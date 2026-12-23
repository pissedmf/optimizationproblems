module

public import BoxMoments.Polynomial.Blocks
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Splitting a product over a finite separable extension

The trace-dual basis recovers the original coordinates from the values
under all embeddings. We apply it to each positive-degree coefficient.
-/

@[expose] public section

noncomputable section

open Finset Module Polynomial

namespace BoxMoments.Blocks

variable {ι κ F K L : Type*} [Fintype κ] [DecidableEq κ]
  [Field F] [Field K] [Algebra F K] [Field L] [Algebra F L] [IsAlgClosed L]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]

theorem detect (B : Basis κ F K) (v : κ → L)
    (h : ∀ σ : K →ₐ[F] L, ∑ i, σ (B i) * v i = 0) (k : κ) : v k = 0 := by
  calc
    _ = ∑ i, algebraMap F L (Algebra.trace F K (B.traceDual k * B i)) * v i := by
      simp [B.trace_traceDual_mul, ite_mul]
    _ = ∑ σ : K →ₐ[F] L, σ (B.traceDual k) * ∑ i, σ (B i) * v i := by
      simp_rw [trace_eq_sum_embeddings L, sum_mul, map_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ = 0 := sum_eq_zero fun σ _ => by rw [h, mul_zero]

theorem recover (B : Basis κ F K) (u : κ → Polynomial L)
    (h : ∀ σ : K →ₐ[F] L, (∑ i, C (σ (B i)) * u i).natDegree = 0) (k : κ) :
    (u k).natDegree = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [natDegree_le_iff_coeff_eq_zero]
  intro r hr
  refine detect B (fun i => (u i).coeff r) (fun σ => ?_) k
  have hh := coeff_eq_zero_of_natDegree_lt ((h σ).trans_lt hr)
  simpa only [finsetSum_coeff, coeff_C_mul] using hh

variable [Fintype ι] [DecidableEq ι]

theorem rigid (B : Basis κ F K) (v : ι → Basis κ F K) {c : K} (hc : c ≠ 0)
    (u : ι × κ → Polynomial L)
    (h : ∀ k, Grid.value (window ι κ)
      (project B (equation (fun i => v i) c) k) (C.comp (algebraMap F L)) u = 0) :
    ∀ j, (u j).natDegree = 0 := by
  rintro ⟨i,k⟩
  refine recover (v i) (fun r => u (i,r)) (fun σ => ?_) k
  let φ := C.comp σ.toRingHom
  have hφ : φ.comp (algebraMap F K) = C.comp (algebraMap F L) := by
    apply RingHom.ext
    intro t
    exact congrArg C (σ.commutes t)
  have he := reassemble B (equation (fun i => v i) c) φ u
  rw [hφ, equation_value] at he
  have hprod : (∏ i, ∑ j, φ (v i j) * u (i,j)) = φ c :=
    sub_eq_zero.mp (he.symm.trans (sum_eq_zero fun j _ => by rw [h, zero_mul]))
  have hunit : IsUnit (∏ i, ∑ j, φ (v i j) * u (i,j)) := hprod.symm ▸
    (isUnit_iff_ne_zero.mpr hc).map φ
  exact natDegree_eq_zero_of_isUnit (IsUnit.prod_iff.mp hunit i (mem_univ i))

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

def system (B : Basis κ (ZMod p) K) (v : ι → Basis κ (ZMod p) K) (c : K) :
    Path.Systems (ι × κ) p :=
  fun _ => univ.toList.map (project B (equation (fun i => v i) c))

/-- Inputs expressed in the basis of each factor. -/
def product (v : ι → Basis κ (ZMod p) K) (x : ι × κ → ℤ) :=
  ∏ i, ∑ j, (x (i,j) : ZMod p) • v i j

theorem good (B : Basis κ (ZMod p) K) (v : ι → Basis κ (ZMod p) K) {c : K}
    (hc : c ≠ 0) (x : ι × κ → ℤ) (hx : product v x = c) (d : ℕ) :
    Path.Good (window ι κ) (system B v c) d x := by
  have : FiniteDimensional (ZMod p) K := B.finiteDimensional_of_finite
  let f := equation (fun i => v i) c
  have h : Grid.value (window ι κ) f (RingHom.id K)
      (fun i => algebraMap (ZMod p) K (x i)) = 0 := by
    unfold f
    rw [equation_value, sub_eq_zero]
    simpa [product, Algebra.smul_def, mul_comm] using hx
  constructor
  · intro l _ hd g hg
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
    let φ := ZMod.castHom (Nat.ordProj_dvd p l) (ZMod (l^p.factorization l))
    have he := congrArg φ (project_zero B f (fun i => (x i : ZMod p)) h k)
    simpa only [Grid.value, map_zero, map_sum, map_mul, map_prod, map_pow,
      RingHom.id_apply, map_intCast, f, φ] using he
  · intro l inst hd u _ _ he
    have hl : l = p := (Nat.prime_dvd_prime_iff_eq inst.out Fact.out).mp hd
    subst l
    refine rigid B v hc u fun k => ?_
    rw [RingHom.ext_zmod (C.comp (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))
      (C.comp (Path.reduce hd))]
    exact he _ (List.mem_map.mpr ⟨k, mem_toList.mpr (mem_univ k), rfl⟩)

end BoxMoments.Blocks
