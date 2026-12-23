module

public import BoxMoments.Polynomial.Systems
public import Mathlib.Data.Matrix.Mul

/-!
# A simultaneous system of products after an affine change

The support lies in the degree-two simplex, even though all input
variables may appear in every equation. Rigidity uses the invertible
matrix over the residue ring and transports it through arbitrary base
change. Each transformed coordinate of a polynomial path is a unit.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.AffinePairs

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

def linear (A : Matrix ι ι R) (b : ι → R) (i : ι) : MvPolynomial ι R :=
  C (b i) + ∑ j, C (A i j) * X j

omit [DecidableEq ι] in
theorem linear_degree [Nontrivial R] (A : Matrix ι ι R) (b : ι → R) (i : ι) :
    (linear A b i).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

omit [DecidableEq ι] in
theorem linear_value (A : Matrix ι ι R) (b : ι → R) (v : ι → R) (i : ι) :
    eval v (linear A b i) = b i + A.mulVec v i := by
  simp [linear, Matrix.mulVec, dotProduct]

/-- If every transformed coordinate is constant, the original path is constant. -/
theorem recover (A : Matrix ι ι R) (b : ι → R) (hA : IsUnit A)
    (φ : R →+* S) (u : ι → Polynomial S)
    (h : ∀ i, (eval₂Hom (Polynomial.C.comp φ) u (linear A b i)).natDegree = 0) :
    ∀ i, (u i).natDegree = 0 := by
  let ψ := Polynomial.C.comp φ
  let M := ψ.mapMatrix A
  let v (i : ι) := Polynomial.C ((u i).eval 0)
  have hu : M.mulVec u = M.mulVec v := by
    funext i
    have he := Polynomial.eq_C_of_natDegree_eq_zero (h i)
    rw [Polynomial.coeff_zero_eq_eval_zero] at he
    simpa [linear, M, ψ, v, Matrix.mulVec, dotProduct, Polynomial.eval_finsetSum] using he
  have he := Matrix.mulVec_injective_of_isUnit (hA.map ψ.mapMatrix) hu
  intro i
  rw [show u i = v i from congrFun he i]
  simp [v]

abbrev Index (ι : Type*) := ι × Bool

def equation (A : Matrix (Index ι) (Index ι) R) (b : Index ι → R) (c : ι → R) (i : ι) :=
  linear A b (i,false) * linear A b (i,true) - C (c i)

omit [DecidableEq ι] in
theorem equation_degree [Nontrivial R] (A : Matrix (Index ι) (Index ι) R)
    (b : Index ι → R) (c : ι → R) (i : ι) : (equation A b c i).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (Nat.add_le_add (linear_degree _ _ _) (linear_degree _ _ _)))
    (by simp))

theorem rigid [IsDomain S] (A : Matrix (Index ι) (Index ι) R)
    (b : Index ι → R) (c : ι → R) (hA : IsUnit A) (hc : ∀ i, IsUnit (c i))
    (φ : R →+* S) (u : Index ι → Polynomial S)
    (h : ∀ i, eval₂Hom (Polynomial.C.comp φ) u (equation A b c i) = 0) :
    ∀ i, (u i).natDegree = 0 := by
  refine recover A b hA φ u ?_
  rintro ⟨i,j⟩
  have he := h i
  rw [equation, map_sub, map_mul, eval₂Hom_C, sub_eq_zero] at he
  refine Polynomial.natDegree_eq_zero_of_isUnit
    (isUnit_of_dvd_unit ?_ ((hc i).map (Polynomial.C.comp φ)))
  rw [← he]
  cases j
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

variable {q : ℕ} [NeZero q]

def equations (A : Matrix (Index ι) (Index ι) (ZMod q)) (b : Index ι → ZMod q)
    (c : ι → ZMod q) := univ.toList.map (equation A b c)

def Solves (A : Matrix (Index ι) (Index ι) (ZMod q)) (b : Index ι → ZMod q)
    (c : ι → ZMod q) (x : Index ι → ℤ) : Prop :=
  let y := b + A.mulVec (fun i => (x i : ZMod q))
  ∀ i, y (i,false) * y (i,true) = c i

omit [NeZero q] in
theorem good (hq : 1 < q) (A : Matrix (Index ι) (Index ι) (ZMod q))
    (b : Index ι → ZMod q) (c : ι → ZMod q) (hA : IsUnit A) (hc : ∀ i, IsUnit (c i))
    (K : ℕ) (x : Index ι → ℤ) (h : Solves A b c x) :
    Path.Good (Grid.simplex (Index ι) 2) (Path.system (equations A b c)) K x := by
  have : Fact (1 < q) := ⟨hq⟩
  apply Path.system_good
  · intro P hP
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
    exact Grid.simplex_supported (equation_degree _ _ _ _)
  · intro P hP
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
    rw [equation, map_sub, map_mul, eval_C, linear_value, linear_value, sub_eq_zero]
    exact h i
  · intro p hp hd u _ _ ht
    exact rigid A b c hA hc (Path.reduce hd) u fun i =>
      ht _ (List.mem_map.mpr ⟨i, mem_toList.mpr (mem_univ _), rfl⟩)

omit [DecidableEq ι] [NeZero q] in
theorem length_cost (H q : ℝ) (hH : 0 < H) (hq : 0 < q) :
    (H / min H √q) ^ Fintype.card (Index ι) ≤
      max 1 (H^(2 * Fintype.card ι) / q^Fintype.card ι) := by
  rcases le_total H √q with h | h
  · rw [min_eq_left h, div_self hH.ne', one_pow]
    exact le_max_left _ _
  · rw [min_eq_right h, Fintype.card_prod, Fintype.card_bool, mul_comm, div_pow, pow_mul √q,
      Real.sq_sqrt hq.le]
    exact le_max_right _ _

omit [NeZero q] in
/-- The cube estimate of §6 for an arbitrary invertible mixing of all pairs. -/
theorem count [Nonempty ι] {A₀ ε : ℝ} {K H : ℕ}
    (h : Path.Tiled (Grid.simplex (Index ι) 2) K (ε / (2 * Fintype.card ι)) A₀)
    (hq : 1 < q) (hH : 0 < H) (A : Matrix (Index ι) (Index ι) (ZMod q))
    (b : Index ι → ZMod q) (c : ι → ZMod q) (hA : IsUnit A) (hc : ∀ i, IsUnit (c i))
    (a : Index ι → ℤ) (E : Finset (Index ι → ℤ)) (he : E ⊆ sites a (fun _ => H))
    (hx : ∀ x ∈ E, Solves A b c x) :
    (E.card : ℝ) ≤ A₀ * (H : ℝ)^ε *
      max 1 ((H : ℝ)^(2 * Fintype.card ι) / (q : ℝ)^Fintype.card ι) := by
  let L := min (H : ℝ) √(q : ℝ)
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hq' : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq.le
  have hl : 1 ≤ L := le_min hH' (by simpa using Real.sqrt_le_sqrt hq')
  have hfit : L^2 ≤ (q : ℝ) :=
    (pow_le_pow_left₀ (zero_le_one.trans hl) (min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (Nat.cast_nonneg _))
  have ht := h.bound q hq (Path.system (equations A b c)) a (fun _ => H) (fun _ => L)
    (fun _ => hl) (fun _ => min_le_left _ _) (Grid.simplex_fits hl hfit) E he
    (fun x hxe => good hq A b c hA hc K x (hx x hxe))
  have hlen : 0 < (H : ℝ) := by positivity
  have hv : volume (fun _ : Index ι => H) ^ (ε / (2 * Fintype.card ι)) = (H : ℝ)^ε := by
    have hp : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [volume, vol, sides, prod_const, card_univ, Fintype.card_prod, Fintype.card_bool]
    rw [mul_comm (Fintype.card ι) 2, ← Real.rpow_natCast_mul hlen.le]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  simp only [hv, sides, prod_const, card_univ] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (length_cost (ι := ι) _ _ hlen
    (zero_lt_one.trans_le hq')) (mul_nonneg h.nonneg (by positivity)))

end BoxMoments.AffinePairs
