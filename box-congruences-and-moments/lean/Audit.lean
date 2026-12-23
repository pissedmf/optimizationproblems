module

public import BoxMoments

/-!
# Independent statement checks and axiom audit

Run with lake env lean Audit.lean. This file is outside the library.
The downstream checks use the resolution and curve inputs directly.
They construct the arithmetic models before applying the estimates.
The verifier separately loads all private module data for the dependency audit.
-/

@[expose] public section

open Finset BoxMoments

namespace Audit

/-- The prime-power result with both sides of the normalized moment expanded. -/
theorem power_check (n : ℕ) [NeZero n]
    {pairs : Geometry.FixedPair → Prop} (hv : ∀ X, pairs X → X.inequality)
    (input : Relative.Restrictions pairs (fun _ : Fin n => 1)) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p a q : ℕ) [NeZero q], p.Prime → q = p^a → 1 < q →
    ∀ (c : Fin n → ZMod q) (b : Fin n → ℤ) (H : Fin n → ℕ) (s : Fin n → Finset ℤ)
      (w : Fin n → ℤ → ℂ), (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (b i) (H i)) →
    (∑ u : ZMod q, ∏ i, ‖∑ x ∈ s i, w i x *
      ZMod.stdAddChar (c i * (x : ZMod q)⁻¹ * u)‖ ^ 2) / (q : ℝ) ≤
      K * (∏ i, (H i : ℝ)) ^ ε *
      univ.sup' univ_nonempty (fun J : Finset (Fin n) =>
        (∏ i ∈ J, (H i : ℝ)) / ((J.lcm (fun i => addOrderOf (c i)) : ℕ) : ℝ)) *
      ∏ i, ∑ x ∈ s i, ‖w i x‖ ^ 2 := by
  obtain ⟨K, hk, h⟩ := reciprocal_prime_power (Relative.ranges hv input (fun _ => Nat.one_pos)) he
  refine ⟨K, hk, ?_⟩
  intro p a q inst hp heq hq c b H s w hh hs
  have ht := h p a q hp heq hq c b H s w hh hs
  rw [Sharp, mixed_eq] at ht
  exact ht

/-- Modular hyperbolas as a count of actual integer tuples. -/
theorem hyperbola_check {n : ℕ} [NeZero n] {ε : ℝ}
    {pairs : Geometry.FixedPair → Prop} (hv : ∀ X, pairs X → X.inequality)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (input : Relative.Required pairs (Grid.rect (fun _ : Fin n => 1)) ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ), 1 < q → ∀ c : ZMod q, IsUnit c →
    ∀ (b : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) →
    (({x ∈ Fintype.piFinset (fun i => (Ico (b i + 1) (b i + 1 + (H i : ℤ)) : Finset ℤ)) |
      (∏ i, ((x i : ℤ) : ZMod q)) = c}.card : ℕ) : ℝ) ≤
      A * (∏ i, (H i : ℝ)) ^ ε * max 1 ((∏ i, (H i : ℝ)) / (q : ℝ)) := by
  obtain ⟨A,hA,h⟩ := PathGeometry.products hv (Relative.PathInputs.models input).realize
    (fun _ => Nat.one_pos) hε hε'
  exact ⟨A,hA,fun _ hq _ hc b _ hh => modular_hyperbola h hq hc b hh⟩

/-- All moduli with an unnormalized frequency sum. -/
theorem repeated_check {k : ℕ} (hk : 0 < k)
    {pairs : Geometry.FixedPair → Prop} (hv : ∀ X, pairs X → X.inequality)
    (input : Relative.Restrictions pairs (fun _ : Fin k => 1)) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
      ∀ (a : ℤ) (H : ℕ), 0 < H → ∀ s ⊆ units q a H, ∀ c : ZMod q, IsUnit c →
      ∀ w : ℤ → ℂ, (∑ u : ZMod q, ‖∑ x ∈ s, w x *
        ZMod.stdAddChar (c * (x : ZMod q)⁻¹ * u)‖ ^ (2*k)) ≤
        K * ((q : ℝ) + (H : ℝ)^k) * (H : ℝ)^ε * (∑ x ∈ s, ‖w x‖^2)^k := by
  obtain ⟨K, hK, h⟩ := Repeated.all_moduli hk he (Relative.ranges hv input (fun _ => Nat.one_pos))
  exact ⟨K, hK, fun _ _ hq _ _ hh _ hs _ hc w => Repeated.unnormalized hK h hq hh hs hc w⟩

/-- Independent expansion of the normalization, both extrema and local powers. -/
theorem adelic_check (n : ℕ) [NeZero n]
    {pairs : Geometry.FixedPair → Prop} (hv : ∀ X, pairs X → X.inequality)
    (input : Relative.Restrictions pairs (fun _ : Fin n => 1)) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (c : Fin n → ZMod q) (b : Fin n → ℤ) (H : Fin n → ℕ) (s : Fin n → Finset ℤ)
      (w : Fin n → ℤ → ℂ), (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (b i) (H i)) →
    (∑ u : ZMod q, ∏ i, ‖∑ x ∈ s i, w i x *
      ZMod.stdAddChar (c i * (x : ZMod q)⁻¹ * u)‖ ^ 2) / (q : ℝ) ≤
      K * (∏ i, (H i : ℝ)) ^ ε *
      (Adelic.forests c).inf' (Adelic.forests_nonempty c) (fun F =>
        univ.sup' univ_nonempty (fun J : Finset (Fin n) =>
          (∏ i ∈ J, (H i : ℝ)) / ((J.lcm (fun i => ∏ p ∈ q.primeFactors,
            p^(if p ∈ F then (addOrderOf (c i)).factorization p
               else Adelic.keep (fun j => (addOrderOf (c j)).factorization p)
                 ((addOrderOf (c i)).factorization p))) : ℕ) : ℝ))) *
      ∏ i, ∑ x ∈ s i, ‖w i x‖ ^ 2 := by
  obtain ⟨K, hk, h⟩ := Adelic.arbitrary_conductors
    (Relative.ranges hv input (fun _ => Nat.one_pos)) he
  refine ⟨K, hk, ?_⟩
  intro q inst hq c b H s w hh hs
  have ht := h q hq c b H s w hh hs
  rw [mixed_eq] at ht
  exact ht

/-- Equation (7.3), with both square norms and the character product expanded. -/
theorem bilinear_check {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {ε : ℝ} (he : 0 < ε)
    {pairs : Geometry.FixedPair → Prop} (hv : ∀ X, pairs X → X.inequality)
    (h1 : Relative.Restrictions pairs (fun _ : Fin r => 1))
    (h2 : Relative.Restrictions pairs (fun _ : Fin s => 1)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q], 1 < q → ∀ c : ZMod q, IsUnit c →
      ∀ (a b : ℤ) (H K : ℕ), 0 < H → 0 < K → ∀ X ⊆ units q a H, ∀ Y ⊆ units q b K,
      ∀ w v : ℤ → ℂ, ‖∑ y ∈ Y, v y * ∑ x ∈ X, w x *
        ZMod.stdAddChar ((x : ZMod q)⁻¹ * (c * (y : ZMod q)⁻¹))‖ /
        (√((H : ℝ)*K) * √(∑ x ∈ X, ‖w x‖^2) * √(∑ y ∈ Y, ‖v y‖^2)) ≤
        A * ((H : ℝ)*K)^ε * ((q : ℝ) * (((H : ℝ)^r)⁻¹ + (q : ℝ)⁻¹) *
          (((K : ℝ)^s)⁻¹ + (q : ℝ)⁻¹)) ^ (((r*s*2 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨A, hA, ha⟩ := Bilinear.inverse_product hr hs he
    (Relative.ranges hv h1 (fun _ => Nat.one_pos))
    (Relative.ranges hv h2 (fun _ => Nat.one_pos))
  refine ⟨A, hA, ?_⟩
  intro q inst hq c hc a b H K hh hk X hx Y hy w v
  have ht := ha q hq c hc a b H K hh hk X hx Y hy w v
  simp only [Bilinear.inverseSum, bilinear, wave, reciprocal, one_mul] at ht
  exact ht

/-- Nonconstant fractions, vanishing weights at poles and an unnormalized sum. -/
theorem field_check (n : ℕ) [NeZero n] (d : Fin n → ℕ) (ε : ℝ)
    (he : 0 < ε) (he' : ε ≤ 1)
    {pairs : Geometry.FixedPair → Prop} (hv : ∀ X, pairs X → X.inequality)
    (hd : ∀ i, 0 < d i) (input : Relative.Required pairs (Grid.rect d) ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f : Fraction.Data p d)
      (a : Fin n → ℤ) (H : Fin n → ℕ) (s : Fin n → Finset ℤ) (w : Fin n → ℤ → ℂ),
      (∀ i, s i ⊆ interval (a i) (H i)) → (∀ i, H i ≤ p) →
      (∀ i, ∀ x ∈ s i, (f.Q i).eval (x : ZMod p) = 0 → w i x = 0) →
      ∀ L : Fin n → ℝ, (∀ i, 1 ≤ L i) → (∀ i, L i ≤ H i) → (∏ i, L i ^ d i) ≤ p →
      (∑ u : ZMod p, ∏ i, ‖∑ x ∈ s i, w i x *
        ZMod.stdAddChar ((f.P i).eval (x : ZMod p) / (f.Q i).eval (x : ZMod p) * u)‖^2) ≤
        p * C * (∏ i, (H i : ℝ))^ε * (∏ i, ∑ x ∈ s i, ‖w i x‖^2) * ∏ i, H i / L i :=
  PathGeometry.prime_field hv (Relative.PathInputs.models input).realize hd he he'

/-- Distinct rational values in a signed box. A single representative per
quotient is needed. No multiplicity bound on the pairs is asserted. -/
theorem values_check (b c : ℕ) (hbc : b.Coprime c) {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs) :
    ∀ η ε : ℝ, 0 < η → 0 < ε → ∃ M : ℕ, ∀ N U V : ℕ, M ≤ N →
      (U : ℝ) * V ≤ (N : ℝ)^(1-η) → ∀ u : ℤ, IsUnit (u : ZMod N) →
      ∀ s : Finset (ℤ × ℤ), (∀ z ∈ s, z.1.natAbs ≤ U ∧ z.2.natAbs ≤ V ∧
        IsUnit (z.1 : ZMod N) ∧ IsUnit (z.2 : ZMod N) ∧
        (z.1 : ZMod N)^b = (u : ZMod N) * (z.2 : ZMod N)^c) →
      ((s.image (fun z => (z.1 : ℚ)^b / (z.2 : ℚ)^c)).card : ℝ) < (N : ℝ)^ε :=
  Incidence.values hbc hv hp.models (Incidence.models hi (max b c))

/-- Two arbitrary supports and coefficients with the four scales written separately. -/
theorem pair_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs)
    (hc : Relative.Restrictions pairs (fun _ : Fin 2 => 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (c d : ZMod q) (H K : ℕ), 0 < H → 0 < K →
      ∀ a b : ℤ, ∀ s ⊆ units q a H, ∀ t ⊆ units q b K, ∀ w v : ℤ → ℂ,
      (∑ u : ZMod q, ‖(∑ x ∈ s, w x * ZMod.stdAddChar (c * (x : ZMod q)⁻¹ * u)) *
        (∑ y ∈ t, v y * ZMod.stdAddChar (d * (y : ZMod q)⁻¹ * u))‖^2) / (q : ℝ) ≤
        A * ((H : ℝ)*K)^ε *
          max (max 1 ((H : ℝ) / addOrderOf c)) (max ((K : ℝ) / addOrderOf d)
            ((H : ℝ) * K / Nat.lcm (addOrderOf c) (addOrderOf d))) *
          ((∑ x ∈ s, ‖w x‖^2) * ∑ y ∈ t, ‖v y‖^2) :=
  Incidence.two_lists hv hp.models (Incidence.models hi) hc.models.realize

/-- The full-volume loss in Theorem 11.1. A prime contributes via the
number of orders divisible by its whole power in the joint conductor. -/
theorem triple_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs)
    (two : Relative.Restrictions pairs (fun _ : Fin 2 => 1))
    (three : Relative.Restrictions pairs (fun _ : Fin 3 => 1)) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (c : Fin 3 → ZMod q) (u : Fin 3 → ℤ) (H : Fin 3 → ℕ)
        (s : Fin 3 → Finset ℤ) (w : Fin 3 → ℤ → ℂ),
      (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (u i) (H i)) →
      let M := ∏ i, (H i : ℝ)
      let m := fun i => addOrderOf (c i)
      let Q := univ.lcm m
      let L := √(√((∏ p ∈ Q.primeFactors,
        let a := Q.factorization p
        let j := (univ.filter (fun i => p^a ∣ m i)).card
        p^(if 3 ≤ a then if j = 2 then 2*a/3 else if j = 3 then a/3 else 0 else 0) : ℕ) : ℝ))
      (∑ v : ZMod q, ∏ i, ‖∑ x ∈ s i, w i x *
        ZMod.stdAddChar (c i * (x : ZMod q)⁻¹ * v)‖ ^ 2) / (q : ℝ) ≤
        A * M^ε * max (univ.sup' univ_nonempty (fun J : Finset (Fin 3) =>
          (∏ i ∈ J, (H i : ℝ)) / ((J.lcm m : ℕ) : ℝ))) (M * L / Q) *
        ∏ i, ∑ x ∈ s i, ‖w i x‖^2 := by
  obtain ⟨A,hA,h⟩ := Triples.with_star
    (Incidence.three_lists hv hp.models (Incidence.models hi)
      two.models.realize three.models.realize) ε he
  refine ⟨A,hA,?_⟩
  intro q inst c u H s w hh hs
  have ht := h q c u H s w hh hs
  rw [mixed_eq,Triples.star_explicit (m := Triples.indices c) (fun i => addOrderOf_pos _)] at ht
  exact ht

/-- Both special-width ranges, with all permutations and the closed boundary. -/
theorem widths_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs)
    (two : Relative.Restrictions pairs (fun _ : Fin 2 => 1))
    (three : Relative.Restrictions pairs (fun _ : Fin 3 => 1))
    (four : Relative.Restrictions pairs (fun _ : Fin 4 => 1)) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (c : Fin 3 → ZMod q) (u : Fin 3 → ℤ) (H : Fin 3 → ℕ)
        (s : Fin 3 → Finset ℤ) (w : Fin 3 → ℤ → ℂ),
      (∀ i, addOrderOf (c i) = q) → (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (u i) (H i)) →
      ∀ p : Equiv.Perm (Fin 3),
      let X : ℝ := H (p 0)
      let Y : ℝ := H (p 1)
      let Z : ℝ := H (p 2)
      let side := fun x y : ℝ => x ≤ q ∧ y ≤ q ∨ (q:ℝ) ≤ x ∧ (q:ℝ) ≤ y
      side (X^2*Z) (Y^2*Z) ∨ side (X^2) ((Y*Z)^2) →
      let M := ∏ i, (H i : ℝ)
      (∑ v : ZMod q, ∏ i, ‖∑ x ∈ s i, w i x *
        ZMod.stdAddChar (c i * (x : ZMod q)⁻¹ * v)‖ ^ 2) / (q : ℝ) ≤
        A * M^ε * max 1 (M / q) * ∏ i, ∑ x ∈ s i, ‖w i x‖^2 := by
  obtain ⟨A,hA,h⟩ := Incidence.widths hv hp.models (Incidence.models hi)
    two.models.realize three.models.realize four.models.realize he
  refine ⟨A,hA,?_⟩
  intro q inst c u H s w hc hh hs p X Y Z side hr
  let f : Fin 3 → Widths.Input q := fun i =>
    ⟨⟨c i,u i,H i,hh i,s i,hs i,w i⟩,Widths.full_unit (c i) (hc i)⟩
  exact h.permute f p hr

open Polynomial PadicInt in
/-- The p-adic leading-ratio bound. The set of unit classes precedes the
two polynomials and both lower bounds on the coefficient valuations. -/
theorem ratio_check (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ B D : ℕ, 0 < D ∧ ∀ p [Fact p.Prime], ∀ k : ℕ, 0 < k →
      ∃ s : Finset (ZMod (p^k)), s.card ≤ B ∧
      ∀ i j : ℕ, ∀ F G : ℤ_[p][X], ∀ hF : F.leadingCoeff ≠ 0, ∀ hG : G.leadingCoeff ≠ 0,
      F.natDegree = m → G.natDegree = n → F.coeff 0 = 1 → G.coeff 0 = 1 →
      (∀ a, 0 < a → (p:ℤ_[p])^i ∣ F.coeff a) →
      (∀ a, 0 < a → (p:ℤ_[p])^i ∣ G.coeff a) →
      (∀ a, 0 < a → (p:ℤ_[p])^j ∣ (F*G).coeff a) →
      k + F.leadingCoeff.valuation + G.leadingCoeff.valuation + D.factorization p ≤ i+j →
      toZModPow k ↑(unitCoeff hF) ^ (n / Nat.gcd n m) *
      (toZModPow k ↑(unitCoeff hG) ^ (m / Nat.gcd n m))⁻¹ ∈ s := by
  obtain ⟨B,D,hD,h⟩ := Divisors.ratio_classes m n hm hn
  refine ⟨B,D,hD,?_⟩
  intro p hp k hk
  obtain ⟨s,hs,hr⟩ := h p k hk
  refine ⟨s,hs,?_⟩
  intro i j F G hF hG hm' hn' hf hg ha hb hc he
  simpa only [Divisors.unitPart,dite_eq_left hF,dite_eq_left hG] using
    hr i j F G hm' hn' hf hg ha hb hc he

open Polynomial in
/-- Lemma 9.1. Parameters and coefficients have bounded logarithmic height
in the translated coordinates. The two polynomials and the common
denominator are chosen before the sites. -/
theorem parameters_check (d : ℕ) {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs) (γ α : ℝ) (hg : 0 < γ) (ha : 0 < α) :
    ∃ C A N₀ : ℕ, ∀ B : Patch.Problem, N₀ ≤ B.N → B.Valid d γ →
      (B.N : ℝ)^α ≤ B.E.card →
      ∃ (P Q : ℤ[X]) (m : ℤ), 0 < m ∧ m.natAbs ≤ B.N^A ∧
        P.natDegree ≤ C ∧ Q.natDegree ≤ C ∧
        (∀ j, (P.coeff j).natAbs ≤ B.N^A) ∧ (∀ j, (Q.coeff j).natAbs ≤ B.N^A) ∧
        ∃ s ⊆ B.E.image (fun z => (z.1-B.a,z.2-B.b)), (B.N : ℝ)^(α/2) ≤ s.card ∧
          ∀ z ∈ s, ∃ t : ℚ, (∃ a b : ℤ, b ≠ 0 ∧ a.natAbs ≤ B.N^A ∧ b.natAbs ≤ B.N^A ∧
            t = (a:ℚ) / b) ∧
            (P.map (Int.castRingHom ℚ)).eval t = (m:ℚ)*z.1 ∧
            (Q.map (Int.castRingHom ℚ)).eval t = (m:ℚ)*z.2 :=
  Incidence.rational hv hp.models (Incidence.models hi d) hg ha

/-- The full real-length estimate, starting with fixed projective pairs.
There is no counting assumption. The models remain explicit. -/
theorem geometry_check {n : ℕ} [NeZero n] {d : Fin n → ℕ}
    (pairs : Geometry.FixedPair → Prop)
    (hv : ∀ X, pairs X → X.inequality)
    (hm : Relative.Restrictions pairs d)
    (hd : ∀ j, 0 < d j) {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ, 1 < q → ∀ (c : Coeff (Fin n) (ZMod q)) (a : Fin n → ℤ)
      (H : Fin n → ℕ) (L : Fin n → ℝ), (∀ i, 1 ≤ L i) → (∀ i, L i ≤ H i) →
      ∀ E ⊆ Fintype.piFinset (fun i => Ico (a i + 1) (a i + 1 + (H i : ℤ))),
      (∀ x ∈ E, Grid.top d c ∅ (fun i => (x i : ZMod q)) = 0 ∧
        ∀ J : Finset (Fin n), J.Nonempty → (∏ i ∈ J, L i ^ d i) ≤
          C * (addOrderOf (Grid.top d c J (fun i => (x i : ZMod q))) : ℝ)) →
      (E.card : ℝ) ≤ K * (∏ i, (H i : ℝ))^ε * ∏ i, (H i : ℝ) / L i := by
  obtain ⟨K,hK⟩ := Relative.leading hv hm hd hc he
  exact ⟨K,hK.nonneg,hK.bound⟩

/-- Uniformly changing the modulus without geometric assumptions. -/
theorem modulus_check {n : ℕ} (d : Fin n → ℕ) (γ : ℝ) :
    ∃ b : ℕ, ∀ q : ℕ, 1 < q → ∀ (c : Coeff (Fin n) (ZMod q)) (H : Fin n → ℕ),
      (∀ i, 0 < H i) → 2 ≤ ∏ i, H i → ∀ E ⊆ sites 0 H,
      (∀ x ∈ E, Leading.Strong d c H γ x) →
      ∃ N : ℕ, 1 < N ∧ N ≤ (∏ i, H i)^b ∧
        ∃ v : Coeff (Fin n) (ZMod N), ∀ x ∈ E, Leading.Strong d v H γ x := by
  obtain ⟨b,hb⟩ := Modulus.reduce d γ
  refine ⟨b,?_⟩
  intro q hq c H hH hM E he hs
  obtain ⟨N,hn,hu,v,hv⟩ := hb q hq c H hH hM E he hs
  exact ⟨N,hn,hu,Modulus.extend d v,hv⟩

/-- Path theorem for every translated finite subset. The local tests
and the degree cutoff are displayed independently of the wrappers. -/
theorem paths_check {pairs : Geometry.FixedPair → Prop} {n : ℕ} [NeZero n]
    (Λ : Finset (Fin n → ℕ)) (ε : ℝ) (hΛ : Path.Window Λ) (he : 0 < ε) (he' : ε ≤ 1)
    (hv : ∀ X, pairs X → X.inequality) (hm : Relative.Required pairs Λ ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ), 1 < q → ∀ (F : ℕ → List (Coeff (Fin n) (ZMod q)))
      (a : Fin n → ℤ) (H : Fin n → ℕ) (L : Fin n → ℝ),
      (∀ j, 1 ≤ L j) → (∀ j, L j ≤ H j) → (∀ e ∈ Λ, (∏ j, L j ^ e j) ≤ q) →
      ∀ E ⊆ Fintype.piFinset (fun i => Ico (a i + 1) (a i + 1 + (H i : ℤ))),
      (∀ x ∈ E, (∀ p : ℕ, p.Prime → p ∣ q → ∀ f ∈ F p,
        Grid.value Λ f (ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)))
          (fun j => (x j : ZMod (p ^ q.factorization p))) = 0) ∧
        ∀ (p : ℕ) [Fact p.Prime] (hp : p ∣ q) (u : Fin n → Polynomial (AlgebraicClosure (ZMod p))),
          (∀ i, (u i).natDegree ≤
            ⌈192 * (n:ℝ)^3 * ((1 + Λ.card * Λ.sup (fun e => ∑ j, e j) : ℕ) : ℝ) / ε⌉₊) →
          (∀ i, (u i).eval 0 = x i) →
          (∀ f ∈ F p, Grid.value Λ f (Polynomial.C.comp (Path.reduce hp)) u = 0) →
          ∀ i, (u i).natDegree = 0) →
      (E.card : ℝ) ≤ A * (∏ j, (H j : ℝ))^ε * ∏ j, (H j : ℝ)/L j := by
  obtain ⟨_,A,_,ht⟩ := Relative.endpoint hv hm hΛ he he'
  refine ⟨A,ht.nonneg,?_⟩
  intro q hq F a H L hl hh hf E hE hg
  refine ht.bound q hq F a H L hl hh hf E hE ?_
  unfold Path.cutoff Path.complexity
  rw [Fintype.card_fin]
  exact hg

/-- A finite integral test works over every algebraically closed field. -/
theorem witness_check {n : ℕ} (Λ : Finset (Fin n → ℕ)) (K : ℕ) :
    ∃ tests : Finset (Witness.Base Λ), ∀ (L : Type) [Field L] [IsAlgClosed L]
      (φ : Witness.Base Λ →+* L),
      (∀ B ∈ tests, φ B = 0) ↔ ∃ a : Path.Slots (Fin n) K → L,
        (∀ i, a (i,0) = Witness.point φ i) ∧
        (∀ j, Witness.eqn φ j (Path.paths a) = 0) ∧
        ∃ j : Fin n × Fin K, a (j.1,j.2.succ) ≠ 0 := by
  refine ⟨Witness.tests Λ K,fun L _ _ φ => ?_⟩
  have hh : (∀ B ∈ Witness.tests Λ K, φ B = 0) ↔ Witness.Admits φ K := by
    rw [Witness.path_iff,← Witness.generates,Ideal.span_le]
    simp [Set.subset_def,RingHom.mem_ker]
  rw [hh]
  exact ⟨fun ⟨a,h,g⟩ => ⟨a,h.initial,h.roots,g⟩,
    fun ⟨a,h,h',g⟩ => ⟨a,⟨h,h'⟩,g⟩⟩

open Smooth Asymptotic Patch in
/-- The incidence estimate, including the r-1 discrepancy. -/
theorem incidence_check {pairs : Geometry.FixedPair → Prop} {d : ℕ}
    (hv : ∀ X, pairs X → X.inequality) (hi : Birational.SmoothBlowups pairs)
    (r : ℕ) (hr : 3 ≤ r) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (P : MvPolynomial (Variables (Slot d) (Fin r)) Geo) (C : ℝ), P ≠ 0 ∧
    ∀ (N : ℕ), 1 < N → ∀ (c : Slot d → ℤ) (x : Fin r → ℤ × ℤ),
      (∀ i, satisfies N (equation c) (x i) ∧ smooth N (equation c) (x i)) →
      value P (fun j => c j) (Smooth.point ∘ x) ≠ 0 →
      (r-1:ℝ) * Real.log N ≤ (1+δ) * ((∑ j, height (c j)) +
        ∑ i, (height (x i).1 + height (x i).2)) + C :=
  Incidence.resolved hv hi d r hr δ hδ

open AdicTests Patch in
/-- All the extra tests use the same parameters, including at bad primes. -/
theorem local_patch_check {pairs : Geometry.FixedPair → Prop} {d : ℕ}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs) (γ α : ℝ) (hg : 0 < γ) (ha : 0 < α) :
    ∃ D C N₀ : ℕ, ∀ (A : Problem) (L : Family), N₀ ≤ A.N → A.Valid d γ →
      (∀ p : ℕ, ∀ [Fact p.Prime], p ∣ A.N → (L p).length ≤ d ∧ ∀ t ∈ L p,
        t.G.totalDegree ≤ d ∧ ∀ z ∈ A.E, ‖MvPolynomial.eval ![(z.1 : ℚ_[p]), (z.2 : ℚ_[p])] t.G‖ ≤ t.B) →
      (A.N : ℝ)^α ≤ A.E.card →
      ∃ W : A.Piece D C, (A.N : ℝ)^(α/4) ≤ W.T.card ∧
        ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ A.N → ∀ t ∈ L p, ∀ i,
          ‖(MvPolynomial.eval₂Hom Polynomial.C
            ![W.P.map (Int.castRingHom ℚ_[p]), W.Q.map (Int.castRingHom ℚ_[p])] t.G).coeff i‖ ≤ t.B :=
  AdicTests.patches hv hp.models (Incidence.models hi (2*d)) γ α hg ha

open Pairing.Local.Ratio Polynomial in
/-- A universal identity before any specialization, including the
homogenization, the constant-term correction and the ideal powers. -/
theorem identity_check (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ (P : ℤ[X]) (Δ L e : ℕ), 0 < Δ ∧ 0 < L ∧ P.coeff 0 ≠ 0 ∧
      (∃ U V : ℤ[X], P * U + derivative P * V = C (Δ : ℤ)) ∧
      let b := n / Nat.gcd n m
      let c := m / Nat.gcd n m
      let F := genericPoly false m
      let G := genericPoly true n
      let A := F.coeff m ^ b * G.coeff 0 ^ c
      let B := G.coeff n ^ c * F.coeff 0 ^ b
      let I := (changes F ⊔ changes G) * changes (F*G) * (Ideal.span {A,B})^P.natDegree
      let Z := (F.coeff 0 * G.coeff 0)^e * (L * F.coeff m * G.coeff n *
        ∑ i ∈ range (P.natDegree+1), (P.coeff i : CoeffRing) * A^i * B^(P.natDegree-i))
      ∃ N : ℕ, 0 < N ∧ ∃ a : ℕ → CoeffRing,
        (∀ j < N, a j ∈ I^(N-j)) ∧ Z^N = ∑ j ∈ range N, a j * Z^j :=
  Rees.identity hm hn

open Surface Polynomial in
/-- General points for both coordinate pairs impose the curve bound. -/
theorem curve_check {L : Type} [Field L] [Algebra ℂ L] (a : ℕ)
    (P : Fin 4 → L[X]) (t : Fin a → L) (hp : ∑ i, P i = 0)
    (hm : ∃ i, 0 < (P i).natDegree)
    (hx : AlgebraicIndependent ℂ (Sum.elim (fun i => (P 0).eval (t i)) (fun i => (P 1).eval (t i))))
    (hy : AlgebraicIndependent ℂ (Sum.elim (fun i => (P 2).eval (t i)) (fun i => (P 3).eval (t i)))) :
    2*a ≤ ∑ i, (P i).natDegree := by
  simpa using curve (K := ℂ) P t hp hm ⟨hx,hy⟩

open Surface Polynomial in
/-- The four-coordinate surface, with no height conjecture. -/
theorem surface_check (b : ℕ) {L : Type} [Field L] [CharZero L] [Algebra ℂ L]
    (x : Fin 2 → L) (h : AlgebraicIndependent ℂ x) (z : ℂ[X]) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range (surface b x))) = 2 ∧
    (∑ i, family b z i) = 0 ∧ (∏ i, family b z i) + (1+X)^4 = X^(4*b)*z^4 ∧
    ∀ t : ℝ, Boundary.divisor t ∈ closure Boundary.effective ↔ 3/4 ≤ t :=
  ⟨dimension b h,sum_four _ _,contact b z,Boundary.threshold⟩

/-- The earlier separate-coordinate estimate in the reduced cyclic group.
Only one incidence degree is needed. -/
theorem separate_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs) (hc : Relative.Restrictions pairs (fun _ : Fin 2 => 1))
    (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (c d : ZMod q) (H K : ℕ), Nat.lcm (addOrderOf c) (addOrderOf d) = q →
      0 < H → 0 < K →
      ∀ a b : ℤ, ∀ s ⊆ units q a H, ∀ t ⊆ units q b K, ∀ w v : ℤ → ℂ,
      (∑ u : ZMod q, ‖(∑ x ∈ s, w x * ZMod.stdAddChar (c * (x : ZMod q)⁻¹ * u)) *
        (∑ y ∈ t, v y * ZMod.stdAddChar (d * (y : ZMod q)⁻¹ * u))‖^2) / (q : ℝ) ≤
        A * ((H : ℝ)*K)^ε *
          max (max 1 ((H : ℝ) / addOrderOf c)) (max ((K : ℝ) / addOrderOf d)
            ((H : ℝ) * K * Separate.extra c d / q)) *
          ((∑ x ∈ s, ‖w x‖^2) * ∑ y ∈ t, ‖v y‖^2) :=
  Separate.full (Incidence.patches hv hp.models (Incidence.models hi 2))
    (Relative.ranges hv hc (fun _ => Nat.one_pos)) he

open Pairing in
/-- The two-sixth-power collision bound, without geometric hypotheses. -/
theorem sixth_check {p r q H K : ℕ} [NeZero q] (hp : p.Prime) (hr : r.Prime)
    (ho : 2 < p) (hlt : p < r) (hq : q = p^6*r^6) (c d : ZMod q)
    (hc : IsUnit c) (hd : IsUnit d) (hv : H*K ≤ q)
    (a b : ℤ) (s t : Finset ℤ) (hs : s ⊆ units q a H) (ht : t ⊆ units q b K)
    (w v : ℤ → ℂ) (i j : ℕ)
    (hij : (i = p^2 ∧ j = r^2) ∨ (i = r^2 ∧ j = p^2)) :
    let X (x : ℤ) := c * (x : ZMod q)⁻¹
    let Y (y : ℤ) := d * (y : ZMod q)⁻¹
    (∑ e ∈ ((s ×ˢ t) ×ˢ (s ×ˢ t)) with
      X e.1.1 + Y e.1.2 = X e.2.1 + Y e.2.2 ∧
      Nat.gcd q (X e.1.1 + Y e.1.2).val = i ∧ Nat.gcd q (X e.1.1 - Y e.2.2).val = j,
      ‖w e.1.1 * v e.1.2‖ * ‖w e.2.1 * v e.2.2‖) ≤
      (√2+4)^2 * ((∑ x ∈ s, ‖w x‖^2) * ∑ y ∈ t, ‖v y‖^2) := by
  have hh := Secants.sixth (p := p) (r := r) ⟨hp,hr,ho,hlt,hq⟩ hc hd hv
  have h : Secants.Bound H K c d i j ((√2+4)^2) := by
    rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hh.1
    exact hh.2
  let X (x : ℤ) := c * (x : ZMod q)⁻¹
  let Y (y : ℤ) := d * (y : ZMod q)⁻¹
  have hz : cell (reciprocal c) (reciprocal d) s t i j =
      ((s ×ˢ t) ×ˢ (s ×ˢ t)).filter (fun e =>
        X e.1.1 + Y e.1.2 = X e.2.1 + Y e.2.2 ∧
        Nat.gcd q (X e.1.1 + Y e.1.2).val = i ∧ Nat.gcd q (X e.1.1 - Y e.2.2).val = j) := by
    ext e
    simp only [mem_cell,mem_filter,mem_product,depth,target,dual,Pi.neg_apply,sub_eq_add_neg,
      reciprocal,X,Y]
  have hw := h a b s hs t ht w v
  rw [hz] at hw
  exact hw

/-- The two-prime alternative needs only the two-variable leading estimate. -/
theorem small_check {pairs : Geometry.FixedPair → Prop} (hv : ∀ X, pairs X → X.inequality)
    (h : Relative.Restrictions pairs (fun _ : Fin 2 => 1)) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (p r q : ℕ) [NeZero q], p.Prime → r.Prime → p ≠ r →
      (q = p^3*r^3 ∨ q = p^3*r^4) →
      ∀ (c d : ZMod q) (H K : ℕ), IsUnit c → IsUnit d → 0 < H → 0 < K →
      ∀ a b : ℤ, ∀ s ⊆ units q a H, ∀ t ⊆ units q b K, ∀ w v : ℤ → ℂ,
      (∑ u : ZMod q, ‖(∑ x ∈ s, w x * ZMod.stdAddChar (c * (x : ZMod q)⁻¹ * u)) *
        (∑ y ∈ t, v y * ZMod.stdAddChar (d * (y : ZMod q)⁻¹ * u))‖^2) / (q : ℝ) ≤
        A * ((H : ℝ)*K)^ε *
          max (max 1 ((H : ℝ) / q)) (max ((K : ℝ) / q) ((H : ℝ) * K / q)) *
          ((∑ x ∈ s, ‖w x‖^2) * ∑ y ∈ t, ‖v y‖^2) := by
  obtain ⟨A,hA,ha⟩ := Secants.two_lists (Relative.ranges hv h (fun _ => Nat.one_pos)) he
  refine ⟨A,hA,?_⟩
  intro p r q inst hp hr hn hq c d H K hc hd hh hk
  have hw := ha p r q hp hr hn hq c d H K hc hd hh hk
  rw [Pairing.scale₂,Nat.lcm_self] at hw
  exact hw

open Periods Filter in
/-- The two-stage extraction with all three coefficientwise conclusions. -/
theorem wide_check (h : ∀ d, Patch.IntegralSupply d) {k : ℕ} (hk : 0 < k)
    {α : ℝ} (ha : 0 < α) :
    ∃ (d : ℕ) (θ δ : ℝ), 0 < d ∧ 0 < θ ∧ 0 < δ ∧ ∀ᶠ G : ℕ in atTop,
      ∀ (S : Frame) (J : S.System) (X Y Z : ℕ) (E : Points),
      S.T*S.F*S.L*S.R ≤ G^k → 0 < X → 0 < Y → 0 < Z →
      S.L < X*Z*G^2 → S.R < Y*Z*G^2 → X*Y*Z^2*G^4 ≤ S.T*S.L*S.R →
      Box E X Y Z → J.On E → (G:ℝ)^α ≤ E.card →
      (∀ a : ℤ, ((E.filter (fun t => t.2.2 = a)).card:ℝ) ≤ (G:ℝ)^θ) →
      ∃ (A B C : Polynomial ℤ) (s : Finset ℤ), (G:ℝ)^δ ≤ s.card ∧
        (∀ t ∈ s, (A.eval t,B.eval t,C.eval t) ∈ E) ∧
        Set.InjOn (fun t => (A.eval t,B.eval t,C.eval t)) s ∧
        A.natDegree ≤ d ∧ B.natDegree ≤ d ∧ C.natDegree ≤ d ∧
        (↑(S.T*S.F):Polynomial ℤ) ∣ S.A*A+S.B*B+((S.T:ℤ)*J.C:ℤ)*A*B ∧
        (S.L:Polynomial ℤ) ∣ J.left.A*A+J.left.B*C+J.left.C*A*C ∧
        (S.R:Polynomial ℤ) ∣ J.right.A*B+J.right.B*C+J.right.C*B*C := by
  obtain ⟨d,θ,δ,hd,ht,hu,hw⟩ := Periods.wide h hk ha
  refine ⟨d,θ,δ,hd,ht,hu,?_⟩
  filter_upwards [hw,eventually_gt_atTop 0] with G hc hg
  intro S J X Y Z E hn hx hy hz hl hr hv hb hj he hf
  have hh : S.Wide X Y Z (G^2) :=
    ⟨hx,hy,hz,by positivity,hl,hr,by rwa [← pow_mul]⟩
  obtain ⟨W,hW⟩ := hc hn hh hb hj he hf
  exact ⟨W.X,W.Y,W.Z,W.nodes,hW,W.point,W.inj,W.first,W.second,W.third,
    W.center,W.left,W.right⟩

open Periods Filter in
/-- Bounds on reduced solution sets with three types of edge data. -/
theorem reduced_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs) {α : ℝ} (ha : 0 < α) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ G : ℕ in atTop, ∀ (T : Triangle) (E : Points) (p r s X Y Z : ℕ),
      T.M*T.L*T.R ≤ G^k → 0 < X → 0 < Y → 0 < Z →
      X ≤ T.M*T.L → Y ≤ T.M*T.R → Z ≤ T.L*T.R → Box E X Y Z →
      (∀ t ∈ E, T.center.Solves t.1 t.2.1 ∧ T.left.Solves t.1 t.2.2 ∧
        T.right.Solves t.2.1 t.2.2) →
      ((∃ u v, T.Fourth p r s u v ∧ (Z ≤ r*s ∨ v = r ∧ X ≤ p*s ∨ u = s ∧ Y ≤ p*r) ∧
          X*Y*Z*G^4 ≤ p^2*u*v) ∨
       (T.Fifth p r ∧ ((T.left.Mixed s s ∧ T.L = s^4 ∧ X*Y*Z*G^4 ≤ p*r*s^3) ∨
        (T.left.Mixed s (s^2) ∧ T.L = s^3 ∧ X*Y*Z*G^4 ≤ p*r*s))) ∨
       (T.Cubes p r s ∧ X*Y*Z*G^4 ≤ p*r*s ∧ ∃ a : ZMod p, ∀ t ∈ E, (t.1:ZMod p) = a)) →
      (E.card:ℝ) < (G:ℝ)^α := by
  have h := fun d => Incidence.patches hv hp.models (Incidence.models hi d)
  obtain ⟨d,_,hc⟩ := Triangle.cubes h hk ha
  filter_upwards [Triangle.bound h hk ha,hc,eventually_gt_atTop 0] with G hb hu hg
  intro T E p r s X Y Z hn hx hy hz hl hr ht hbox hs he
  have hsite : T.Sites E X Y Z := ⟨hbox,hs,hx,hy,hz,hl,hr,ht⟩
  rcases he with ⟨u,v,hh,hsel,hcost⟩|⟨hh,hh'⟩|⟨hh,hcost,a,hf⟩
  · exact hh.few hb hn hsite hsel hcost
  · rcases hh' with ⟨hm,he,hcost⟩|⟨hm,he,hcost⟩
    · exact hh.shallow hm he hb hn hsite hg hcost
    exact hh.deep hm he hb hn hsite hg hcost
  exact hu.refined hh hn hsite hcost a hf

open Periods Filter Reductions in
/-- Weighted estimates in fixed input classes at actual reciprocal frequencies. -/
theorem classes_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs) {α : ℝ} (ha : 0 < α) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ G : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (a b c : ZMod q) (g : Grid) (E : Points)
      (X Y Z : ℕ) (A : Triple → Prop) (I J K : Finset ℤ) (w v u : ℤ → ℂ),
      g.Fits a b c → g.size ≤ G^k → g.Region E X Y Z → g.Regime G X Y Z A →
      (∀ x ∈ E, Grid.Units q x) → (∀ x ∈ E, A (Grid.diagonal (Grid.target a b c x))) →
      E ⊆ I ×ˢ (J ×ˢ K) →
      profNorm E (fun x => reciprocal a x.1 + reciprocal b x.2.1 + reciprocal c x.2.2)
        (fun x => w x.1 * (v x.2.1 * u x.2.2)) ≤
          (G:ℝ)^α * (twoNorm I w * (twoNorm J v * twoNorm K u)) := by
  obtain ⟨d,hd⟩ := CubeRatios.ready
    (fun d => Incidence.patches hv hp.models (Incidence.models hi d)) hk ha
  filter_upwards [hd] with G hr
  intro q inst a b c g E X Y Z A I J K w v u hf hn hb hh hu ht he
  exact hh.profile hr hn hb hf hu ht he w v u

/-- The five-term density in Theorem 12.1, with three independent lengths. -/
theorem triangle_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs) (two : Relative.Restrictions pairs (fun _ : Fin 2 => 1))
    (three : Relative.Restrictions pairs (fun _ : Fin 3 => 1)) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (p s r a b d : ℕ),
      p.Prime → s.Prime → r.Prime → p ≠ s → p ≠ r → s ≠ r →
      (a = 3 ∨ a = 4) → (b = 3 ∨ b = 4) → (d = 3 ∨ d = 4) →
      ∀ (c : Fin 3 → ZMod q) (z : Fin 3 → ℤ) (H : Fin 3 → ℕ)
        (U : Fin 3 → Finset ℤ) (w : Fin 3 → ℤ → ℂ),
      addOrderOf (c 0) = p^a*s^b → addOrderOf (c 1) = p^a*r^d →
      addOrderOf (c 2) = s^b*r^d → (∀ i, 0 < H i) → (∀ i, U i ⊆ units q (z i) (H i)) →
      let M := ∏ i, (H i : ℝ)
      (∑ v : ZMod q, ∏ i, ‖∑ x ∈ U i, w i x *
        ZMod.stdAddChar (c i * (x : ZMod q)⁻¹ * v)‖ ^ 2) / (q : ℝ) ≤
        A * M^ε * max 1 (max ((H 0:ℝ)/(p^a*s^b:ℕ)) (max ((H 1:ℝ)/(p^a*r^d:ℕ))
          (max ((H 2:ℝ)/(s^b*r^d:ℕ)) (M/(p^a*s^b*r^d:ℕ))))) *
          ∏ i, ∑ x ∈ U i, ‖w i x‖^2 := by
  obtain ⟨A,ha,h⟩ := TriangleMoment.triangle hv hp.models (Incidence.models hi)
    two.models.realize three.models.realize he
  refine ⟨A,ha,?_⟩
  intro q inst p s r a b d h₁ h₂ h₃ hps hpr hsr ha hb hd c z H U w hi hj hk hh hs
  let D : Cycles.Layout := ⟨0,1,2,by decide,by decide,by decide⟩
  let N : Conflicts.Powers :=
    ⟨p,s,r,a,b,d,h₁,h₂,h₃,hps,hpr,hsr,by omega,by omega,by omega⟩
  have ht := h q c N D H z U ⟨hi,hj,hk⟩ ⟨ha,hb,hd⟩ hh hs w
  rw [mixed_eq] at ht
  exact ht

open Triples Adelic in
/-- Proposition 13.1 for the union of all eligible fifth-power patterns. -/
theorem fifth_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs) (two : Relative.Restrictions pairs (fun _ : Fin 2 => 1))
    {γ ε : ℝ} (hg : 0 < γ) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (c : Fin 3 → ZMod q)
      (N : Conflicts.Powers) (D : Cycles.Layout) (H : Fin 3 → ℕ)
      (z : Fin 3 → ℤ) (s : Fin 3 → Finset ℤ),
      N.Orders D (indices c) → q = N.Q → N.Odd → N.a = 5 → N.b = 5 → N.d = 5 →
      (∀ i, 0 < H i) → (∀ i, H i ≤ addOrderOf (c i)) →
      (∏ i, (H i:ℝ)) * (q:ℝ)^γ ≤ q → (∀ i, s i ⊆ units q (z i) (H i)) →
      Uniform c s → ∀ F ⊆ equalPairs (box s) (part c univ),
      (∀ e ∈ F, EdgeWidths.TwoDeep N c e) → ∀ w : Fin 3 → ℤ → ℂ,
      (∑ e ∈ F, ‖∏ i, w i (e.1 i)‖ * ‖∏ i, w i (e.2 i)‖) ≤
        C * (q:ℝ)^ε * ∏ i, ∑ x ∈ s i, ‖w i x‖^2 := by
  obtain ⟨C,hC,h⟩ := TriangleMoment.deeper hv hp.models (Incidence.models hi)
    two.models.realize hg he
  exact ⟨C,hC,fun q inst c N D H z s hm hq ho ha hb hd =>
    h q c N D H z s hm hq ⟨ho,ha,hb,hd⟩⟩

open Triples Adelic Obstruction Filter in
/-- Proposition 13.2. The family includes actual units, coefficient orders,
a diagonal pair and uniform margins for all three nonzero readings. -/
theorem obstruction_check :
    ∀ᶠ P : ℕ in atTop, ∃ p r s q : ℕ, ∃ (a : Parameters) (S : Site q p r s a),
      Primes P p r s ∧ Comparable P p r s 8 ∧ q = p^5*r^5*s^5 ∧
      addOrderOf (S.c 0) = p^5*s^5 ∧ addOrderOf (S.c 1) = r^5*p^5 ∧
      addOrderOf (S.c 2) = s^5*r^5 ∧
      (S.x,S.x) ∈ equalPairs (box (S.lists (width P))) (part S.c univ) ∧
      S.Corresponds ∧ S.turn.Corresponds ∧ S.turn.turn.Corresponds ∧
      (∀ t : Reading, Site.Exact p (S.target t) (sign t 0) (sign t 1) ∧
        Site.Exact r (S.target t) (sign t 1) (sign t 2) ∧
        Site.Exact s (S.target t) (sign t 2) (sign t 0)) ∧
      (∀ t : Reading, t ≠ 0 → ∀ w, w ≠ 0 → SignedPeriod p r s a t w →
        (P:ℝ)^((1:ℝ)/12) / (4*8^18) ≤ ratio (width P) p r s w) ∧
      ∀ u ∈ ({areaRatio (width P) p r s,areaRatio (width P) r s p,
        areaRatio (width P) s p r} : Set ℝ), (P:ℝ)^((11:ℝ)/6)/(4*8^8) ≤ u := by
  filter_upwards [family] with P h
  obtain ⟨p,r,s,q,a,S,h⟩ := h
  exact ⟨p,r,s,q,a,S,h.primes,h.comparable,h.modulus,S.first.order,
    S.second.order,S.third.order,h.diagonal,h.localP,h.localR,h.localS,h.depths,h.lower,h.areas⟩

open Projection Periods Patch in
/-- The unconditional cubic area bound and all projected tests. -/
theorem projection_check (J : Projection.System) (S : Size) (E : Points)
    (h : J.On E) (hb : Box E S.X S.Y S.Z) :
    ∃ (v : Triple) (g : ℕ) (D : Projection.Basis v), 0 < g ∧
      J.Minimum S (Projection.scale g v) ∧ g * J.projected g = J.N ∧
      (S.width D.a * S.width D.b * g)^3 ≤ 6^3*(J.N*J.K*S.volume^2) ∧
      (∀ x p, D.project x = p ↔ ∃! k, D.lift p k = x) ∧
      Spread (E.image D.project) Prod.fst (S.width D.a) ∧
      Spread (E.image D.project) Prod.snd (S.width D.b) ∧
      Batch (J.projected g) 3 (E.image D.project) (J.tests D g) := by
  obtain ⟨Q⟩ := J.reduce S
  have hm := Projection.Size.image (S := S) Q.D hb
  exact ⟨Q.v,Q.g,Q.D,Q.positive,Q.minimum,Q.account,Q.area,Q.D.fibre,hm.1,hm.2,
    h.batch Q.D Q.minimum.period⟩

open Triples Adelic Cycles Conflicts EdgeWidths Projection Filter in
/-- The fourth reading on a strict tile, conditional on the geometric data. -/
theorem fourth_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs) {γ α : ℝ} (hg : 0 < γ) (ha : 0 < α) :
    ∃ (d : ℕ) (β : ℝ), 1 ≤ d ∧ 0 < β ∧ ∀ᶠ q : ℕ in atTop,
      ∀ [NeZero q] (c : Index → ZMod q) (N : Powers) (D : Layout) (H : Index → ℕ)
        (z : Index → ℤ) (s : Index → Finset ℤ) (e : Copies),
        N.Orders D (indices c) → q = N.Q → Five N → (∀ i, 0 < H i) →
        (∀ i, H i ≤ addOrderOf (c i)) → (∏ i, (H i:ℝ)) * (q:ℝ)^γ ≤ q →
        (∀ i, s i ⊆ units q (z i) (H i)) → Uniform c s →
        e ∈ equalPairs (box s) (part c univ) → Conflict N c e →
        Conclusion N D s c e H ⌈(q:ℝ)^(γ/100)⌉₊ d α β :=
  fourth_projection hv hp.models (Incidence.models hi 3) hg ha

open Periods Projection Filter in
/-- Corollary 13.4 for an arbitrary usable direction, with parameter sizes. -/
theorem ray_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs) {k : ℕ} {α : ℝ} (hk : 0 < k) (ha : 0 < α) :
    ∃ (d : ℕ) (β : ℝ), 1 ≤ d ∧ 0 < β ∧ ∀ᶠ G : ℕ in atTop,
      ∀ {J : Projection.System} {S : Size} {w : Triple} {E : Points}, J.N ≤ G^k →
        w ≠ 0 → J.Period w → S.radius w * (6*G) ≤ J.N →
        Box E S.X S.Y S.Z → J.On E → (G:ℝ)^α ≤ E.card →
        (∃ W : Piece J.a J.c.swap J.b E 1, (G:ℝ)^(α/4) ≤ W.nodes.card) ∨
        ∃ (v : Triple) (l : ℕ) (D : Projection.Basis v) (R : J.Ray v),
          0 < l ∧ w = Projection.scale l v ∧
          S.width D.a * S.width D.b * G ≤ J.projected R.g ∧
          ∃ W : Patch.PlanarPiece (E.image D.project) (J.tests D R.g) d,
            (G:ℝ)^β ≤ W.nodes.card ∧
            (∀ n ∈ W.nodes, 0 < n ∧ n ≤ (J.projected R.g:ℤ)) ∧
            ∃ f : ℤ → Triple, Set.InjOn f W.nodes ∧
              ∀ n ∈ W.nodes, f n ∈ E ∧ D.project (f n) = Patch.param W.P W.Q n :=
  Lines.projection hv hp.models (Incidence.models hi 3) hk ha

open Triples Adelic FourCubes in
/-- Four distinct prime cubes force arbitrarily large budget losses at volume q. -/
theorem cubes_check (B : ℕ) :
    ∃ (P : Pattern) (c : Index → ZMod P.Q) (H : Index → ℕ),
      (∀ r, B < P.p r) ∧ (∀ i, IsUnit (c i) ∧ addOrderOf (c i) = P.Q) ∧
      (∀ i, 0 < H i) ∧ Function.Injective H ∧ (∏ i, H i) = ∏ r, P.p r ^ 3 ∧
      (site,site) ∈ equalPairs (box (fun i => units P.Q 0 (H i))) (part c univ) ∧
      ∀ r, price P.Q.primeFactors (levels c) (columns c (site,site)) r = P.p r ∧
        B * amount c univ (addOrderOf (Triples.read c (site,site) r)) < ∏ i, H i :=
  limitation B

open Filter in
/-- After the curve test, get both signs off the same exceptional set. -/
theorem section_check {pairs : Geometry.Datum → Prop} {I : Type*} [Finite I]
    (D : Sections.Model pairs I) (hV : Geometry.Truncated pairs)
    (h : ∀ c ∈ D.classes.covering, ¬∀ i, c (D.classes.list i) < 0) (η : ℚ) (he : 0 < η) :
    ∃ C : ℝ, ∀ᶠ x in D.Y.generic,
      D.Y.canonical x ≤ D.Y.count x + (η:ℝ) * D.Y.ample x + C ∧
      ∃ i, -(η:ℝ) * D.Y.ample x - C ≤ Sections.total (D.metric x i) :=
  D.common hV h η he

/-- A single local parameter clears the logarithmic determinant. -/
theorem discrepancy_check {k R K I : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [Field K] [DecidableEq I] [Fintype I] (φ : R →+* K)
    (D : I → Derivation k R R) (t : R) (f : I → Discrepancy.Factor R) (ht : φ t ≠ 0) :
    (∃ a : R, φ t * (Discrepancy.jac φ D t f).det = φ a) ∧
    ((∀ i, Discrepancy.order (f i) = 0) → ∃ a : R, (Discrepancy.jac φ D t f).det = φ a) :=
  ⟨Discrepancy.at_boundary φ D t f ht,Discrepancy.away φ D t f ht⟩

/-- The contact locus in Lemma 2.2, with local dimension read in its coordinate ring. -/
theorem successive_check {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] {d : ι → ℕ} (D : Poles.Problem k F α d)
    (ha : ∀ p, Grid.top d D.c ∅ (Poles.value D.b D.initial) ∈ (D.C.place (D.q p)).vanish (D.m p))
    (hs : ∀ J : Finset ι, J.Nonempty →
      ∑ i ∈ J, d i * Poles.Curve.degree (D.B i) <
        ∑ p, (D.m p - (D.C.place (D.q p)).cap (D.m p)
          (Grid.top d D.c J (Poles.value D.b D.initial)))) :
    (Dimension.atIdeal
      (MvPolynomial.vanishingIdeal k (Dimension.pack '' D.solutions))
      (Dimension.pack D.initial)).height ≤ (Fintype.card ι:ℕ∞)^2 :=
  D.successive ha hs

/-- Simultaneous comparison for the partial-coefficient list. -/
theorem partial_comparison_check {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (r : ℕ) (N : Sections.Classes (Option (Geometry.Blocks ι r)))
    (h : Deformations.Reductions d r N) :
    ∃ (s : Finset (Option (Geometry.Blocks ι r))) (w : Option (Geometry.Blocks ι r) → ℝ),
      (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧
      (∑ i ∈ s, w i • N.list i) ∈
        closure (PointedCone.hull ℝ N.effective : Set (Fin N.dim → ℝ)) :=
  Deformations.comparison h

/-- Contacts in Lemma 2.1. The support is indexed by Fin M.s. -/
theorem monic_contact_check {k F ι α : Type*} [Field k] [Field F] [Algebra k F]
    [IsAlgClosed k] [Fintype ι] [DecidableEq ι] (D : Factors.Family k F ι)
    (M : Factors.Marks D α)
    (ha : ∀ p, ((M.m p:ℤ):WithTop ℤ) ≤ (M.P p).v
      (D.c⁻¹ * (∏ i, (D.P i).eval (Poles.value D.b D.initial i)) - 1))
    (h : ∑ i, (D.P i).natDegree * Poles.Curve.degree (M.B i) <
      ∑ p, (M.m p - ∑ i, ∑ l ∈ Finset.range (D.P i).natDegree,
        (-(M.P p).ord ((D.P i).coeff l)).toNat)) :
    Dimension.localDim (Dimension.pack '' M.locus) (Dimension.pack D.initial) ≤
      (Fintype.card ι:ℕ∞) * M.s :=
  M.contact ha h

/-- Exact identities in arbitrary field extensions. -/
theorem monic_exact_check {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [IsAlgClosed k] [Fintype ι] [DecidableEq ι] (D : Factors.Family k F ι)
    (h : (∏ i, (D.P i).eval (Poles.value D.b D.initial i)) = D.c) :
    Dimension.localDim (Dimension.pack '' {x : Poles.Vector D.n k |
      (∏ i, (D.P i).eval (Poles.value D.b x i)) = D.c}) (Dimension.pack D.initial) ≤
      Fintype.card ι := by
  simpa [Factors.Family.dimension,Factors.Family.solutions,Factors.Family.term,
    sub_eq_zero] using D.exact_product h

/-- The joint Taylor argument in Lemma 2.5, allowing fewer marks. -/
theorem jet_check {k F ι α : Type*} [Field k] [Field F] [Algebra k F]
    [IsAlgClosed k] [Fintype ι] (D : Jets.CurveData k F α ι) {K : ℕ} (hk : 0 < K)
    (ha : ∀ j, MvPolynomial.eval (D.sections D.a) (D.E j) = 0)
    (hm : ∀ i, Poles.Curve.degree (D.B i) < D.m * (K+1))
    (hf : ∀ (p : Fin D.m) (u : ι → Polynomial k), (∀ i, (u i).natDegree ≤ K) →
      (∀ i, (u i).eval 0 = PowerSeries.constantCoeff (D.expansion p (D.sections D.a i))) →
      (∀ j, MvPolynomial.eval₂Hom ((Polynomial.C.comp PowerSeries.constantCoeff).comp
        (D.expansion p).toRingHom) u (D.E j) = 0) → ∀ i, (u i).natDegree = 0) :
    Dimension.localDim {z | ∀ j, MvPolynomial.eval (D.sections z) (D.E j) = 0} D.a ≤
      (Fintype.card ι:ℕ∞) * D.m :=
  D.of_detects hk hf (D.detect hm) ha

/-- The identity comparison in Theorem 3.1, from charts of reduced maps. -/
theorem exact_comparison_check {ι : Type*} [Fintype ι] (K r : ℕ) (hk : 0 < K)
    (Y : Geometry.Numerical (Option Empty)) (D : Deformations.ExactReductions ι K r Y) :
    Y.cls none ∈ Y.eff := by
  obtain ⟨s,w,_,hw,he⟩ := D.comparison hk
  have hz (i : Option Empty) : Y.cls i = Y.cls none := by
    cases i with
    | none => rfl
    | some e => exact e.elim
  rw [Finset.sum_congr rfl (fun i _ => congrArg (w i • ·) (hz i))] at he
  rwa [← Finset.sum_smul,hw,one_smul] at he

/-- The clustered interpolation bound with a single loss for all fields and curves. -/
theorem cluster_check {ι : Type} [Fintype ι] [DecidableEq ι] (Λ : Finset (ι → ℕ))
    (hΛ : Path.Window Λ) (hd : 0 < Cluster.degree Λ) (K : ℕ) (hk : 0 < K)
    (ρ : ℚ) (hr : 0 < ρ) (hr' : ρ < 1/2) (δ : ℝ) (hδ : 3 / (K:ℝ) ≤ δ) :
    ∃ N : ℕ, ∀ (k F α : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
      (S : Clustered.Site k F α Λ K N), S.data.Strict Λ N ρ → S.initial ∈ S.locus →
      ∃ n : ℕ, Dimension.localDim S.locus S.initial ≤ n ∧
        (n:ℝ) ≤ Fintype.card ι * (δ * ∑ p, (S.m p:ℝ)) + Fintype.card ι * (S.s:ℝ) := by
  obtain ⟨N,⟨P⟩⟩ := Cluster.precision hk (show 0 < (ρ:ℝ) by exact_mod_cast hr) hd
  refine ⟨N,fun k F α _ _ _ _ S hs ha =>
    ⟨_,Clustered.Site.interpolation hΛ hd hk hr (by linarith) P hs ha,?_⟩⟩
  rw [← mul_add]
  exact S.expense_bound hk hδ

/-- The clustered case of Theorem 3.1, with no expansion-packet input. -/
theorem clustered_comparison_check {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Finset (ι → ℕ)} (hΛ : Path.Window Λ) (hd : 0 < Cluster.degree Λ)
    {K N r : ℕ} {ρ : ℚ} (P : Cluster.Precision Λ K ρ N) (hk : 0 < K)
    (hr : 0 < (ρ:ℝ)) (hr' : (ρ:ℝ) < 1)
    (Y : Geometry.Numerical (Option (PathGeometry.Labels Λ r)))
    (D : Deformations.ClusterReductions Λ K N ρ r Y) :
    ∃ (s : Finset (Option (PathGeometry.Labels Λ r))) (w : Option (PathGeometry.Labels Λ r) → ℝ),
      (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧ (∑ i ∈ s, w i • Y.cls i) ∈ Y.eff :=
  D.comparison P hk hr hr' hd hΛ

/-- The universal equations give the arithmetic models without (V). -/
theorem incidence_model_check {pairs : Geometry.FixedPair → Prop}
    (h : Birational.SmoothBlowups pairs) :
    ∀ d n : ℕ, 2 ≤ n → Nonempty (Incidence.Model pairs d n) :=
  Incidence.models h

/-- Scalar extension of the total family, with arbitrary free coordinates. -/
theorem affine_family_check {ι : Type*} [Finite ι] {S : Asymptotic.Scale}
    (V : Geometry.Fibre S ι) (P : LocalHeights.Parameters S) (r : ℕ) (κ : Type*) [Finite κ]
    (L : Type*) [Field L] [Algebra ℚ L] :
    Families.RationallyDense (Families.relations V P r κ) ∧
      ((Families.relations V P r κ).map (MvPolynomial.map (algebraMap ℚ L))).IsPrime :=
  ⟨Families.dense V P r κ,Families.integral V P r κ⟩

open Filter in
/-- One tuple polynomial works simultaneously on a large set of indices. -/
theorem rational_lift_check {ι κ J : Type*} [Finite ι] [Fintype κ]
    {S : Asymptotic.Scale} {V : Geometry.Fibre S ι} {P : LocalHeights.Parameters S}
    {r : ℕ} {Y : Geometry.FixedPair} (M : Families.Model V P r κ)
    (B : Birational.Chart Y M.R) (T : Support.Tests ι κ J)
    {w : MvPolynomial ι S.source} (hw : MvPolynomial.map S.reduce w ∉ V.ideal)
    {O : Y.datum.Point → Prop} (hO : ∀ᶠ y in Y.datum.generic, O y) :
    ∃ Q : LocalHeights.Chart V r T, Q.W.chart = w ∧
      ∃ u : LocalHeights.Site Q → B.Point, ∀ z,
        M.A.Represents (u z).val (P.coordinates z.i z.x z.c) ∧ O (B.point (u z)) := by
  obtain ⟨D⟩ := M.lift B T hw hO
  exact ⟨D.Q,D.fixed,D.u,fun z => ⟨D.coordinates z,D.inside z⟩⟩

/-- The same integral path certificate works over every field on its open. -/
theorem rigidity_check {ι : Type*} [Fintype ι] {S : Asymptotic.Scale}
    {V : Geometry.Fibre S ι} {K : ℕ} (h : PathGeometry.Free V K)
    (E : Families.Encoding V) (L : Type*) [Field L] :
    ∃ w : Families.Expression E.P.k ι,
      MvPolynomial.map S.reduce (Families.specializeBase E.P w) ∉ V.ideal ∧
      ∀ b : MvPolynomial (Fin E.P.k) ℤ →+* L, ∀ x : ι → L,
        MvPolynomial.eval₂Hom b x w ≠ 0 → Families.Rigid E.equation K b x := by
  obtain ⟨C⟩ := Families.certificate E h
  exact ⟨C.w,C.survives,C.rigid⟩

/-- The slope is chosen before the number of sites. No height inequality is used. -/
theorem partial_models_check {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    {pairs : Geometry.FixedPair → Prop} (h : Relative.PartialGeometry pairs d)
    (S : Asymptotic.Scale) (V : Geometry.Fibre S ι) (b : ℕ) :
    ∃ c, ∀ r : ℕ, 3 ≤ r →
      Nonempty (Geometry.Model (Geometry.FixedPair.dataOf pairs) V d b r c) :=
  h.models.realize S V b

/-- Both geometric models for the path argument, independently of (V). -/
theorem path_models_check {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K : ℕ}
    {pairs : Geometry.FixedPair → Prop} (h : Relative.PathInputs pairs Λ K) :
    PathGeometry.Models (Geometry.FixedPair.dataOf pairs) Λ K :=
  h.models.realize

/-- Repeating a successful witness produces a unit for any power. -/
theorem witness_product_check {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
    {hz : (0 : ι → ℕ) ∈ Λ} {S : Asymptotic.Scale} {V : Geometry.Fibre S ι}
    {D : Families.Patch V} {r K p : ℕ} {G : Relative.Chart D r (Systems.tests Λ hz)}
    (N : ℕ) (hp : p.Prime) (z : G.Point) (h : PathGeometry.clean K z.x z.c p) :
    ∃ j, ¬p ∣ (Relative.Paths.joined K N z j).natAbs :=
  Relative.Paths.unit N hp z h

section MapSpaces

open MapSpaces Deformations

variable {Z ι : Type*} [Fintype Z] [Fintype ι] {r n : ℕ}
    {S : Source} {U : Original S Z ι r} {D : S.α →₀ ℕ}
    {P : Selection U (Original.exponent S n)} (M : Universal P)

/-- The reduced partial-coefficient problem at one power of Frobenius. -/
theorem partial_maps_check [DecidableEq ι] {d : ι → ℕ}
    (a : Grid.rect d → Z) (B : M.Pull D)
    (h : ∀ y j p, B.E y p ≤ MapSpaces.zeros U.C
      (Grid.top d (MapSpaces.Leading.coefficients a (M.z y)) ∅ (M.x y j)) p) :
    Nonempty ((MapSpaces.Leading.base U a D).Amplified (S.p^(S.b*n))) :=
  ⟨MapSpaces.Leading.amplified a B (Original.positive S n) h⟩

/-- Uniform recovery into the full product of clustered contact loci. -/
theorem cluster_maps_check {Λ : Finset (ι → ℕ)} {a : Systems.Entries Λ → Z}
    (h : MapSpaces.Paths.Active U a) (B : M.Pull D)
    (hz : ∀ y j l p, B.E y p ≤ MapSpaces.zeros U.C
      (Cluster.value (M.z y ∘ a) l (M.x y j)) p) (K N : ℕ) :
    Nonempty ((MapSpaces.Paths.base h D K N).Amplified n) :=
  ⟨MapSpaces.Paths.amplified h K N B hz⟩

/-- No prescribed marks, bases or contact equations in the identity case. -/
theorem exact_maps_check {b K : ℕ} {J : Type*} [Fintype J] {a : Fin b → Z}
    {Q : J → Families.Expression b ι} {w : Families.Expression b ι}
    (h : MapSpaces.Exact.Open U a Q w K)
    (he : ∀ y j l, MapSpaces.Exact.test (M.z y ∘ a) (M.x y j) (Q l) = 0) :
    Nonempty ((MapSpaces.Exact.base U).Amplified K (S.p^(S.b*n))) :=
  MapSpaces.Exact.realize M h he

end MapSpaces

/-- Commutation with minima after principalization, on the actual test curve. -/
theorem residual_check {k F α : Type*} [Field k] [Field F] [Algebra k F]
    {C : Poles.Curve k F α} (L : MapSpaces.Uniformizers C) {n : ℕ}
    (T : Pullbacks.Pull n α) (a b : Relative.Div n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Pullbacks.Resolved C T a b) (p : α) :
    T.eff (a - a ⊓ b) p = T.eff a p - T.eff b p :=
  h.positive_part L ha hb p

/-- The clustered comparison on the constructed list, with no reduced degree
identification, deformation estimate or height inequality among the inputs. -/
theorem path_list_check {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ} {K N r : ℕ} {ρ : ℚ}
    {S : Asymptotic.Scale} {V : Geometry.Fibre S ι} {D : Families.Patch V}
    {G : Relative.Chart D r (Systems.tests Λ hz)} {pairs : Geometry.FixedPair → Prop}
    {R : Relative.Resolution pairs G} (A : Relative.Paths.Graphs R K N)
    (h : ∀ c ∈ R.B.covering, Nonempty (Pullbacks.Paths.Curve A c))
    (P : Cluster.Precision Λ K ρ N) (hk : 0 < K) (hr : 0 < (ρ:ℝ)) (hr' : (ρ:ℝ) < 1)
    (hd : 0 < Cluster.degree Λ) (hΛ : Path.Window Λ) :
    ∃ (s : Finset (Option (Fin r × Λ))) (w : Option (Fin r × Λ) → ℝ),
      (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧
      (∑ i ∈ s, w i • (Relative.Paths.list A ρ).cls i) ∈
        closure (PointedCone.hull ℝ R.B.effective : Set (Fin R.B.dim → ℝ)) :=
  Pullbacks.Paths.comparison A h P hk hr hr' hd hΛ

section Boundary

open Surface.Boundary

/-- Exact principal relations on the real divisor presentation of the four pencils. -/
theorem surface_divisors_check :
    LinearMap.ker Surface.Boundary.projection =
      Submodule.span ℝ {d : Surface.Boundary.Divisors |
        ∃ (f : Affine) (h : f ≠ 0), d = Surface.Boundary.principal h} :=
  Surface.Boundary.kernel

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Surface.Boundary.Tower E F} (G : Surface.Boundary.Classes B)

/-- Both the identification and numerical equivalence use the blowup formulas. -/
theorem surface_numerical_check :
    Module.finrank ℝ F = 11 ∧ ∀ d e, G.classOf d = G.classOf e ↔ d - e ∈ relations :=
  ⟨G.dimension,G.equivalent⟩

/-- The whole numerical cone, including prime divisors meeting the affine part. -/
theorem surface_global_check (t : ℝ) :
    B.K + B.D + t • B.H =
      (-3+4*t) • B.hyperplane + (2-2*t) • B.pointSum + (1-t) • B.lineSum ∧
    (B.K + B.D + t • B.H ∈
      closure (PointedCone.hull ℝ (Set.range B.prime ∪ Set.range G.horizontal) : Set F)
      ↔ 3/4 ≤ t) :=
  ⟨B.global_formula t,global_threshold G t⟩

end Boundary

section Centres

open Geometry Asymptotic Families

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [Fintype L] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r : ℕ}

/-- The precise ideal of the centre, both on the graph chart and on the affine family. -/
theorem diagonal_center_check {T : Support.Tests ι κ L}
    (P : Relative.Prepared D r T) (A : Families.Model V D.E.P 1 κ) (hr : 3 ≤ r) :
    P.graph.IsPrime ∧ Nonempty ((P.Graph ⧸ P.graph) ≃+* P.M.R) ∧
    Ideal.span (Set.range P.M.difference) = RingHom.ker (P.M.restrict A) ∧
    Nonempty ((P.M.R ⧸ Ideal.span (Set.range P.M.difference)) ≃+* A.R) ∧
    P.denominator ∉ Ideal.span (Set.range P.M.difference) ∧
    ∃ f ∈ Ideal.span (Set.range P.M.difference), P.denominator * f ≠ 0 :=
  ⟨P.graph_prime,⟨P.projection⟩,P.M.center_eq A ⟨0,by omega⟩,
    (P.open_conditions hr).single A,P.meets,(P.open_conditions hr).outside⟩

/-- The actual generators of the combined ideal on the active locus. -/
theorem affine_ideals_check {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    (Q : Relative.Prepared D r (Systems.tests Λ hz)) (K N : ℕ) (hr : 3 ≤ r) :
    (∀ j l, Q.equation (j,l) ∈ Q.testsAt K j) ∧
    Ideal.span (Set.range (Q.word K N)) = (∏ j, Q.testsAt K j) ^ N ∧
    Q.common.map Q.includeRing = ⊤ ∧
    (Q.common ⊔ Ideal.span (Set.range (Q.word K N))).map Q.includeRing = ⊤ := by
  have h := Q.path_conditions hr K N
  refine ⟨?_,h.power,h.first,h.extra⟩
  intro j l
  rw [Relative.Prepared.on_row]
  exact Relative.row_span _ _ _

/-- Specialization of every generator, for any choice of the integral point. -/
theorem generator_check {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    {Q : Relative.Prepared D r (Systems.tests Λ hz)} {B : Relative.Compactification Q}
    (y : B.chart.Point) {K N : ℕ} (w : Relative.Paths.Word Λ K r N) :
    Relative.Prepared.readPoint y (Q.word K N w) =
      ((∏ t, ∏ j, Witness.specialize y.c (y.x j) (w t j).val : ℤ) : ℚ) :=
  Relative.Prepared.word_value y w

end Centres

/-- The full upstream proposition is the only Vojta inequality assumed here. -/
theorem specialization_check (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (Y : Geometry.FixedPair) (P : Vojta.Presentation Y) :
    ∀ η : ℚ, 0 < η → ∃ Z : Set Y.X, IsClosed Z ∧ Z ≠ Set.univ ∧
    ∃ C : ℝ, ∀ x, Y.point x ∉ Z →
      Y.hKD x ≤ (∑ p ∈ Y.contacts x, Real.log (p : ℝ)) + (η : ℝ) * Y.hA x + C :=
  Vojta.specialize v Y P

/-- A downstream test using the named upstream statement, with the remaining
geometric existence assumptions still visible. -/
theorem product_specialization_check {n : ℕ} [NeZero n] {ε : ℝ}
    (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (input : Relative.Required Vojta.compatible (Grid.rect (fun _ : Fin n => 1)) ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ), 1 < q → ∀ c : ZMod q, IsUnit c →
    ∀ (b : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) →
    (({x ∈ Fintype.piFinset (fun i => (Ico (b i + 1) (b i + 1 + (H i : ℤ)) : Finset ℤ)) |
      (∏ i, ((x i : ℤ) : ZMod q)) = c}.card : ℕ) : ℝ) ≤
      A * (∏ i, (H i : ℝ)) ^ ε * max 1 ((∏ i, (H i : ℝ)) / (q : ℝ)) :=
  hyperbola_check (Vojta.fixed_pairs v) hε hε' input

/-- A simultaneous choice of intervals witnessing every subset lower bound. -/
theorem necessity_check {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n q : ℕ) [NeZero q] (H : Fin n → ℕ), (∀ i, 0 < H i) →
      ∃ b : Fin n → ℤ, let s := fun i => units q (b i) (H i)
        (∀ i, (s i).Nonempty) ∧ ∀ (c : Fin n → ZMod q) (J : Finset (Fin n)),
        (∏ i ∈ J, (H i : ℝ)) ^ (1 - ε) * (∏ i, ((s i).card : ℝ)) ≤
          C ^ J.card * ((J.lcm (fun i => addOrderOf (c i)) : ℕ) : ℝ) *
          ((∑ u : ZMod q, ∏ i, ‖∑ x ∈ s i, ZMod.stdAddChar (c i * (x : ZMod q)⁻¹ * u)‖ ^ 2)
            / (q : ℝ)) := by
  obtain ⟨C,hc,h⟩ := Sharpness.uniform he
  refine ⟨C,hc,?_⟩
  intro n q _ H hH
  obtain ⟨b,hb,hm⟩ := h n q H hH
  refine ⟨b,hb,?_⟩
  intro c J
  simpa [weightMass,mass,mixed_eq,wave,reciprocal] using hm c J

/-- Example 2.3 with the local dimension taken in the coordinate ring. -/
theorem moving_example_check (k : Type*) [Field k] [Infinite k] {ρ : ℝ} (hr : ρ < 1)
    {c : ℕ} (hc : 4 < c) (B : ℕ) :
    ∃ b : ℕ, B < b ∧ ρ * ((b:ℝ) + c) < b ∧
      4 < Dimension.localDim (Poles.Example.contact k b c) 0 :=
  Poles.Example.failure k hr hc B

/-- The finite comparison without the duality or density assumptions. -/
theorem volume_check {d : ℕ} {E : Set (Positivity.V d)}
    {C : Set (Positivity.Test d)} (P : Positivity.Data (Sections.cone E) C)
    {I : Type*} [Finite I] (Z : I → Positivity.V d)
    (h : ∀ c ∈ C, ¬∀ i, c (Z i) < 0) :
    ∃ (s : Finset I) (w : I → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧
      ∑ i ∈ s, w i = 1 ∧ (∑ i ∈ s, w i • Z i) ∈ Sections.cone E :=
  P.comparison Z h

open Pairing.Input in
/-- Corollary 10.4 with the minimum over the three partitions. -/
theorem four_inputs_check {pairs : Geometry.FixedPair → Prop}
    (hv : ∀ X, pairs X → X.inequality) (hp : Relative.Planes pairs)
    (hi : Birational.SmoothBlowups pairs)
    (hc : Relative.Restrictions pairs (fun _ : Fin 2 => 1)) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q], ∀ i j k l : Pairing.Input q, ∀ u : ZMod q,
      quadruples i j k l u ≤ C * ((i.H : ℝ) * j.H * k.H * l.H)^ε *
        min (√(score i j * score k l)) (min (√(score i k * score j l)) (√(score i l * score j k))) *
        (i.norm * j.norm * k.norm * l.norm) :=
  four_lists (Incidence.two_lists hv hp.models (Incidence.models hi) hc.models.realize) he

open Averages in
/-- The nonzero-target means for products in prime and extension fields. -/
theorem averages_check {m H q : ℕ} [Fact q.Prime] (h : H < q)
    {K A : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype A]
    (x : A → Fin m → K) :
    ((∑ t ∈ targets (ZMod q) m, (#{z : Box m H | pair q z = t} : ℝ)) /
      (targets (ZMod q) m).card = (H:ℝ)^(2*m) / ((q-1:ℕ):ℝ)^m) ∧
    (∑ b : Fin m → K, ∑ t ∈ positive K, (#{a : A | ∏ i, (x a i + b i) = t} : ℝ)) /
      ((Fintype.card (Fin m → K):ℝ) * (positive K).card) =
      Fintype.card A * (((Fintype.card K - 1 : ℕ) : ℝ) / Fintype.card K)^m /
        ((Fintype.card K - 1 : ℕ) : ℝ) :=
  ⟨pair_mean m h, translated_mean x⟩

section Canonical

local instance : NumberField Vojta.ground :=
  NumberField.of_module_finite ℚ Vojta.ground

/-- The upstream count is exactly the sum over the finite set of rational primes. -/
theorem canonical_count_check (B : Vojta.Choices) (x : B.Point) :
    (∑ p ∈ (B.normalized ∅).contacts x, Real.log (p : ℝ)) =
      OAI.NumberTheory.Vojta.count B.M B.D.support (B.base x Vojta.ground) :=
  B.normalized_count x

/-- No finiteness, count comparison or bounded height difference supplied by the user. -/
theorem canonical_pair_check (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (B : Vojta.Choices) (S : Finset ℕ) :
    ∀ η : ℚ, 0 < η → ∃ Z : Set B.X, IsClosed Z ∧ Z ≠ Set.univ ∧
    ∃ C : ℝ, ∀ x : B.Point, x.val default ∉ Z →
      B.hK (B.base x (AlgebraicClosure ℚ)) ≤
        (∑ p ∈ (B.normalized S).contacts x, Real.log (p : ℝ)) +
          (η : ℝ) * B.hA (B.base x (AlgebraicClosure ℚ)) + C :=
  B.from_upstream v S

end Canonical

end Audit

#print axioms Audit.canonical_count_check
#print axioms Audit.canonical_pair_check
#print axioms Audit.averages_check
#print axioms Audit.moving_example_check
#print axioms Audit.volume_check
#print axioms Audit.four_inputs_check
#print axioms Audit.specialization_check
#print axioms Audit.product_specialization_check
#print axioms Audit.necessity_check
#print axioms Audit.power_check
#print axioms Audit.hyperbola_check
#print axioms Audit.repeated_check
#print axioms Audit.adelic_check
#print axioms Audit.bilinear_check
#print axioms Audit.field_check
#print axioms Audit.values_check
#print axioms Audit.pair_check
#print axioms Audit.triple_check
#print axioms Audit.widths_check
#print axioms Audit.ratio_check
#print axioms Audit.parameters_check
#print axioms Audit.geometry_check
#print axioms Audit.modulus_check
#print axioms Audit.paths_check
#print axioms Audit.witness_check
#print axioms Audit.incidence_check
#print axioms Audit.local_patch_check
#print axioms Audit.identity_check
#print axioms Audit.curve_check
#print axioms Audit.surface_check
#print axioms Audit.separate_check
#print axioms Audit.sixth_check
#print axioms Audit.small_check
#print axioms Audit.wide_check
#print axioms Audit.reduced_check
#print axioms Audit.classes_check
#print axioms Audit.triangle_check
#print axioms Audit.fifth_check
#print axioms Audit.obstruction_check
#print axioms Audit.projection_check
#print axioms Audit.fourth_check
#print axioms Audit.ray_check
#print axioms Audit.cubes_check
#print axioms Audit.section_check
#print axioms Audit.discrepancy_check
#print axioms Audit.successive_check
#print axioms Audit.partial_comparison_check
#print axioms Audit.monic_contact_check
#print axioms Audit.monic_exact_check
#print axioms Audit.jet_check
#print axioms Audit.exact_comparison_check
#print axioms Audit.cluster_check
#print axioms Audit.clustered_comparison_check
#print axioms Audit.incidence_model_check
#print axioms Audit.affine_family_check
#print axioms Audit.rational_lift_check
#print axioms Audit.rigidity_check
#print axioms Audit.partial_models_check
#print axioms Audit.path_models_check
#print axioms Audit.witness_product_check
#print axioms Audit.partial_maps_check
#print axioms Audit.cluster_maps_check
#print axioms Audit.exact_maps_check
#print axioms Audit.residual_check
#print axioms Audit.path_list_check
#print axioms Audit.surface_divisors_check
#print axioms Audit.surface_numerical_check
#print axioms Audit.surface_global_check
#print axioms Audit.diagonal_center_check
#print axioms Audit.affine_ideals_check
#print axioms Audit.generator_check
