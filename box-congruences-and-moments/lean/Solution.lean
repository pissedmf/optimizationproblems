module

public import BoxMoments.Witness.Generators
public import BoxMoments.Divisors.Padic
public import BoxMoments.Sharpness.Conclusion
public import BoxMoments.Obstruction.Conclusion

/-!
# Proofs of the four unconditional comparison targets

This file and Challenge.lean are compiled as separate targets.
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial PadicInt
open scoped Classical

namespace BoxCongruences

open BoxMoments

/-- The locus of points through which there is a nonconstant polynomial
path of degree at most K on the common zero set is cut out by finitely
many integral equations. The entries of a square coefficient matrix on
the monomial set Λ, followed by the coordinates of the point, are the
variables. This holds in every characteristic. -/
theorem path_locus {n : ℕ} (Λ : Finset (Fin n → ℕ)) (K : ℕ) :
    ∃ tests : Finset (MvPolynomial ((↥Λ × ↥Λ) ⊕ Fin n) ℤ),
      ∀ (L : Type) [Field L] [IsAlgClosed L]
        (φ : MvPolynomial ((↥Λ × ↥Λ) ⊕ Fin n) ℤ →+* L),
      (∀ B ∈ tests, φ B = 0) ↔
      ∃ a : (Fin n × Fin (K+1)) → L,
        (∀ i, a (i,0) = φ (MvPolynomial.X (.inr i))) ∧
        (∀ j : Λ, ∑ e : Λ, C (φ (MvPolynomial.X (.inl (j,e)))) *
          ∏ i : Fin n, (∑ k : Fin (K+1), C (a (i,k)) * X^k.val) ^ e.val i = 0) ∧
        ∃ j : Fin n × Fin K, a (j.1,j.2.succ) ≠ 0 := by
  refine ⟨Witness.tests Λ K, fun L _ _ φ => ?_⟩
  have hh : (∀ B ∈ Witness.tests Λ K, φ B = 0) ↔ Witness.Admits φ K := by
    rw [Witness.path_iff, ← Witness.generates, Ideal.span_le]
    simp [Set.subset_def, RingHom.mem_ker]
  rw [hh]
  exact ⟨fun ⟨a,h,g⟩ => ⟨a,h.initial,h.roots,g⟩,
    fun ⟨a,h,h',g⟩ => ⟨a,⟨h,h'⟩,g⟩⟩

/-- The p-adic leading-ratio bound. The set of unit classes precedes the
two polynomials and both lower bounds on the coefficient valuations. -/
theorem leading_ratio (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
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

/-- A simultaneous choice of intervals witnessing every subset lower bound. -/
theorem subset_lower_bound {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n q : ℕ) [NeZero q] (H : Fin n → ℕ), (∀ i, 0 < H i) →
      ∃ b : Fin n → ℤ,
        let s := fun i =>
          (Ico (b i + 1) (b i + 1 + (H i : ℤ))).filter (fun x : ℤ => IsUnit (x : ZMod q))
        (∀ i, (s i).Nonempty) ∧ ∀ (c : Fin n → ZMod q) (J : Finset (Fin n)),
        (∏ i ∈ J, (H i : ℝ)) ^ (1 - ε) * (∏ i, ((s i).card : ℝ)) ≤
          C ^ J.card * ((J.lcm (fun i => addOrderOf (c i)) : ℕ) : ℝ) *
          ((∑ u : ZMod q, ∏ i, ‖∑ x ∈ s i, ZMod.stdAddChar (c i * (x : ZMod q)⁻¹ * u)‖ ^ 2)
            / (q : ℝ)) := by
  obtain ⟨C,hc,h⟩ := Sharpness.uniform he
  refine ⟨C,hc,?_⟩
  intro n q _ H hH
  obtain ⟨b,hb,hm⟩ := h n q H hH
  refine ⟨b,?_⟩
  have eq (i : Fin n) : (Ico (b i + 1) (b i + 1 + (H i : ℤ))).filter
      (fun x : ℤ => IsUnit (x : ZMod q)) = units q (b i) (H i) := by
    ext x
    rw [mem_filter, mem_units]
    rfl
  simp only [eq]
  refine ⟨hb,?_⟩
  intro c J
  simpa [weightMass,mass,mixed_eq,wave,reciprocal] using hm c J

open BoxMoments.Obstruction

/-- For a bilinear polynomial, vanishing at integer points detects
coefficientwise vanishing of every translation difference. -/
private theorem test_period (F : Law) (m : ℕ) (u v : ℤ) :
    F.Period m u v ↔ ∀ X Y : ℤ, (m:ℤ) ∣ F.eval (X+u) (Y+v) - F.eval X Y := by
  have diff (X Y : ℤ) : F.eval (X+u) (Y+v) - F.eval X Y =
      F.A*u + F.B*v + F.C*u*(Y+v) + F.C*v*X := by
    simp only [Law.eval, Int.cast_id]
    ring
  simp only [diff]
  constructor
  · exact fun h => h.at_values
  · intro h
    have he := h 0 (-v)
    have hl := h 0 (1-v)
    have hr := h 1 (-v)
    simp only [neg_add_cancel,sub_add_cancel,mul_zero,mul_one,add_zero] at he hl hr
    exact Law.period_iff.mpr ⟨(dvd_add_right he).mp hl,(dvd_add_right he).mp hr,he⟩

/-- A quantitative obstruction on three edges of exponent five.  At any
three distinct primes of comparable size we can realize signed local
reciprocal equations as integral bilinear congruences. In each of the
three sign patterns with one flipped sign there are nonzero simultaneous
periods, but every such period is long. This is a limitation of the
projection test, with no assertion of an excess moment. -/
theorem long_periods (C : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ P : ℕ in atTop, ∀ p r s : ℕ, p.Prime → r.Prime → s.Prime →
      p ≠ r → p ≠ s → r ≠ s → P ≤ p → P ≤ r → P ≤ s →
      (p : ℝ) ≤ C*P → (r : ℝ) ≤ C*P → (s : ℝ) ≤ C*P →
      let q := p^5*r^5*s^5
      let H := ⌊(P:ℝ)^((5:ℝ)-1/12)⌋₊
      let L := fun a b : ℕ => (H:ℝ) / ((a:ℝ)*b)
      let neg := fun (t : Fin 4) (i : Fin 3) => decide (t.val = i.val + 1)
      let rel := fun (t : Fin 4) (i j : Fin 3) =>
        if neg t i = neg t j then (1:ℤ) else -1
      let law := fun (m l h a : ℕ) (σ u v : ℤ) =>
        -(l:ℤ)*u + (-σ*(m-1:ℤ)*a*h)*v + (-(m:ℤ)*(1+σ*(m-1:ℤ))*l*h)*u*v
      let period := fun (m l h a : ℕ) (σ u v : ℤ) =>
        ∀ X Y : ℤ, ((m^4:ℕ):ℤ) ∣ law m l h a σ (X+u) (Y+v) - law m l h a σ X Y
      ∃ (x : Fin 3 → ℤ) (c : Fin 3 → ZMod q) (a b d : ℕ),
        let edge := fun (m l h a : ℕ) (i j : Fin 3) =>
          ∀ σ u v : ℤ,
            ((c i).val : ZMod (m^5)) * ((x i + (m:ℤ)*l*u : ℤ) : ZMod (m^5))⁻¹ +
              σ * (((c j).val : ZMod (m^5)) * ((x j + (m:ℤ)*h*v : ℤ) : ZMod (m^5))⁻¹) =
              1 + (σ : ZMod (m^5)) * (m-1) ↔ ((m^4 : ℕ) : ℤ) ∣ law m l h a σ u v
        let signed := fun (t : Fin 4) =>
          ∑ i, (if neg t i then -c i else c i) * (x i : ZMod q)⁻¹
        let depth := fun (m : ℕ) (t : Fin 4) (i j : Fin 3) =>
          (m ∣ (signed t).val ↔ neg t i = neg t j) ∧ ¬m^2 ∣ (signed t).val
        let lattice := fun (t : Fin 4) (w : ℤ × ℤ × ℤ) =>
          period p s r a (rel t 0 1) w.1 w.2.1 ∧
          period r p s b (rel t 1 2) w.2.1 w.2.2 ∧
          period s r p d (rel t 2 0) w.2.2 w.1
        0 < H ∧ (∀ i, IsUnit (x i : ZMod q)) ∧
        addOrderOf (c 0) = p^5*s^5 ∧ addOrderOf (c 1) = r^5*p^5 ∧ addOrderOf (c 2) = s^5*r^5 ∧
        edge p s r a 0 1 ∧ edge r p s b 1 2 ∧ edge s r p d 2 0 ∧
        (∀ t, depth p t 0 1 ∧ depth r t 1 2 ∧ depth s t 2 0) ∧
        (∀ t, ∃ w, w ≠ 0 ∧ lattice t w) ∧
        ∀ t, t ≠ 0 → ∀ w, w ≠ 0 → lattice t w →
          (P:ℝ)^((1:ℝ)/12) / (4*C^18) ≤
            max (w.1.natAbs / L p s) (max (w.2.1.natAbs / L p r) (w.2.2.natAbs / L r s)) /
              (((p:ℝ)*r*s)^4 / (L p s * L p r * L r s)) := by
  filter_upwards [Obstruction.large, eventually_gt_atTop 2] with P hl hP
  intro p r s hp hr hs hpr hps hrs hp' hr' hs' hp'' hr'' hs''
  have h : Primes P p r s := ⟨hp,hr,hs,hpr,hps,hrs,hp',hr',hs',hP⟩
  have hh : Comparable P p r s C := ⟨hc,hp'',hr'',hs''⟩
  let q := p^5*r^5*s^5
  have : NeZero q := ⟨by unfold q; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hr.ne_zero)) (pow_ne_zero _ hs.ne_zero)⟩
  obtain ⟨a,S,d⟩ := Obstruction.obstruction (q := q) h hh rfl hl
  refine ⟨S.x,S.c,a.1,a.2.1,a.2.2,d.lengths,S.units,S.first.order,S.second.order,
    S.third.order,d.localP,d.localR,d.localS,?_,?_,?_⟩
  · intro t
    have hx : (Triples.exchange t (S.x,S.x)).1 = S.x := by
      funext i
      simp [Triples.exchange]
    simpa only [Site.Exact,Site.target,Triples.read,Adelic.part,hx,
      reciprocal,RationalData.signed,Triples.sign] using! d.depths t
  · intro t
    obtain ⟨w,hw,e⟩ := d.exists_period t
    exact ⟨w,hw,(test_period _ _ _ _).mp e.atP,(test_period _ _ _ _).mp e.atR,
      (test_period _ _ _ _).mp e.atS⟩
  · intro t ht w hw e
    exact d.lower t ht w hw ⟨(test_period _ _ _ _).mpr e.1,
      (test_period _ _ _ _).mpr e.2.1,(test_period _ _ _ _).mpr e.2.2⟩

end BoxCongruences
