module

public import BoxMoments.Adelic.Local

/-!
# Polynomial certificates on a labelled fibre

For each subset one polynomial vanishes throughout the fibre, with a
specified lower bound for the partial coefficient order at every point.
Tests at different prime powers can all be lifted to the same modulus.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p a h q w r : ℕ} {E : Finset (ι → ℤ)} {J : Finset ι}

def Supports (E : Finset (ι → ℤ)) (J : Finset ι) (q w : ℕ) : Prop :=
  ∃ f : Coeff ι (ZMod q), ∀ x ∈ E, atSite (fun _ => 1) f ∅ x = 0 ∧
    w ≤ addOrderOf (atSite (fun _ => 1) f J x)

theorem Supports.weaken {w' : ℕ} (t : Supports E J q w) (hw : w' ≤ w) : Supports E J q w' := by
  obtain ⟨f, hf⟩ := t
  exact ⟨f, fun x hx => ⟨(hf x hx).1, hw.trans (hf x hx).2⟩⟩

theorem Supports.lift [NeZero q] (t : Supports E J h w) (hd : h ∣ q) : Supports E J q w := by
  obtain ⟨f, hf⟩ := t
  refine ⟨fun e => stretch hd (f e), fun x hx => ?_⟩
  rw [atSite_hom, atSite_hom, (hf x hx).1, map_zero, stretch_order]
  exact ⟨rfl, (hf x hx).2⟩

theorem supports_one (E : Finset (ι → ℤ)) (J : Finset ι) (q : ℕ) : Supports E J q 1 := by
  refine ⟨0, fun x _ => ?_⟩
  simp [atSite, Grid.top]

/-- Clearing the full target equation provides the original order of the subsum. -/
theorem supports_raw (c : ι → ZMod q) (t : ZMod q) (hu : ∀ x ∈ E, ∀ i, IsUnit (x i : ZMod q))
    (ht : ∀ x ∈ E, part c univ x = t)
    (ho : ∀ x ∈ E, w ≤ addOrderOf (part c J x)) : Supports E J q w := by
  let D : RationalData q (fun _ : ι => 1) := RationalData.inverseData q
  refine ⟨D.cleared c t, fun x hx => ?_⟩
  have hd : ∀ i, IsUnit ((D.Q i).eval (x i : ZMod q)) := by
    simpa [D, RationalData.inverseData] using hu x hx
  have he : total (D.phase c) x = t := by rw [RationalData.inverse_phase]; exact ht x hx
  refine ⟨D.vanishes c t x hd he, ?_⟩
  unfold atSite
  rw [D.order_top c t J x hd he, RationalData.inverse_phase]
  exact ho x hx

/-- All the information shared on a labelled fibre. -/
structure LocalFibre {ι : Type*} [LinearOrder ι] (E : Finset (ι → ℤ)) (J : Finset ι)
    (p r : ℕ) (b : ι → ℕ) (c : ι → ZMod q) : Prop where
  prime : p.Prime
  order : ∀ i, addOrderOf (c i) = p^(b i)
  start : r ≤ J.sup b
  unit : ∀ x ∈ E, ∀ i, IsUnit (x i : ZMod q)
  kill : ∀ x ∈ E, p^r • part c J x = 0
  labels : ∀ x ∈ E, ∀ y ∈ E, ∀ i, mark p b c J r i (x i) = mark p b c J r i (y i)

end BoxMoments.Adelic

namespace BoxMoments.Adelic.LocalFibre

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {p a q r : ℕ} {J : Finset ι}
  {E : Finset (ι → ℤ)} {b : ι → ℕ} {c : ι → ZMod (p^a)}

omit [Fintype ι] in
theorem bound (t : LocalFibre E J p r b c) : J.sup b ≤ a := by
  refine Finset.sup_le fun i _ => ?_
  have hp := t.prime
  have : NeZero p := ⟨hp.ne_zero⟩
  have he := Nat.le_of_dvd (pow_pos hp.pos _) (conductor_dvd (c i))
  rw [t.order] at he
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp he

omit [Fintype ι] in
theorem shifts (t : LocalFibre E J p r b c) {x y : ι → ℤ} (hx : x ∈ E) (hy : y ∈ E) :
    ∀ i ∈ J, (p : ℤ) ^ step b r J i ∣ x i - y i := by
  have : NeZero p := ⟨t.prime.ne_zero⟩
  exact fun i hi => mark_dvd t.prime t.order (t.unit x hx i) (t.unit y hy i) hi
    (t.labels x hx y hy i)

/-- If only a truncated amount of precision is needed, use just the shifts. -/
theorem truncated (t : LocalFibre E J p r b c) :
    Supports E J (p^(2*a)) (p^(J.sup b - r)) := by
  have : NeZero p := ⟨t.prime.ne_zero⟩
  rcases E.eq_empty_or_nonempty with he | ⟨y, hy⟩
  · exact ⟨0, fun x hx => by simp [he] at hx⟩
  apply Supports.lift (h := p^(J.sup b - r)) _ (pow_dvd_pow p (by have := t.bound; omega))
  let f := Grid.separate (factors J ∅ y)
  refine ⟨fun e => (f e : ZMod (p^(J.sup b - r))), fun x hx => ?_⟩
  rw [atSite_cast, atSite_cast]
  have he : ∑ i ∈ J, step b r J i = J.sup b - r := by have := sum_all t.start; omega
  constructor
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow, ← he]
    unfold f
    rw [factors_value (disjoint_empty_right J), prod_empty, one_mul]
    exact shifts_dvd _ _ _ _ _ (t.shifts hx hy)
  · have hf : Grid.top (fun _ => 1) f J x = 1 := by simpa [f] using factors_top J ∅ y x
    rw [hf, Int.cast_one, ZMod.addOrderOf_one]

/-- The polynomial at a record, with the full gain from all earlier records. -/
theorem record (t : LocalFibre E J p r b c) {i : ι} (hi : i ∈ records b r J) :
    Supports E J (p^(2*a)) (p^(score b r J i)) := by
  have : NeZero p := ⟨t.prime.ne_zero⟩
  rcases E.eq_empty_or_nonempty with he | ⟨y, hy⟩
  · exact ⟨0, fun x hx => by simp [he] at hx⟩
  rcases mem_filter.mp hi with ⟨hi, hpos⟩
  let T := through J i
  let L := later J i
  let S := ∑ j ∈ T, step b r J j
  let v : ℤ := (mark p b c J r i (y i)).val
  let A (j : ι) : ℤ := (p^(level b r J i) • c j).val
  have hv : (v : ZMod (p^a)) = mark p b c J r i (y i) := by
    simp only [v, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hA (j : ι) : (A j : ZMod (p^a)) = p^(level b r J i) • c j := by
    simp only [A, Int.cast_natCast, ZMod.natCast_zmod_val]
  have ho : addOrderOf (v : ZMod (p^a)) = p^(step b r J i) := by
    rw [hv, mark, ite_eq_left hi, reciprocal_order _ (t.unit y hy i)]
    exact scaled_order t.prime _ (t.order i) _
  have hs : S ≤ a := (sum_le t.start i).trans t.bound
  apply Supports.lift (h := p^(a+S)) _ (pow_dvd_pow p (by omega))
  refine ⟨fun e => (productTest T L y A v e : ZMod (p^(a+S))), fun x hx => ?_⟩
  constructor
  · refine productTest_vanish (disjoint J i) y A x v (step b r J) (fun j _ => t.unit x hx j)
      ?_ (fun j hj => t.shifts hx hy j (mem_filter.mp hj).1)
    simp_rw [hv, hA]
    rw [t.labels y hy x hx i]
    exact tail_equation t.order (t.unit x hx) (t.kill x hx) hi
  · have he : Grid.top (fun _ => 1) (productTest T L y A v) J x = v := by
      simpa only [partition] using productTest_top (disjoint J i) y A x v
    rw [atSite_cast, he, gain t.prime hpos v ho, add_comm (step _ _ _ _)]
    exact le_rfl

/-- Realize the best exponent by a single test for this subset. -/
theorem best (t : LocalFibre E J p r b c) (z : ZMod (p^a))
    (ht : ∀ x ∈ E, part c univ x = z)
    (hr : ∀ x ∈ E, p^r ≤ addOrderOf (part c J x)) :
    Supports E J (p^(2*a)) (p^(precision b r J)) := by
  have : NeZero p := ⟨t.prime.ne_zero⟩
  unfold precision
  rcases le_or_gt ((records b r J).sup (score b r J)) r with h | h
  · rw [max_eq_left h]
    exact (supports_raw c z t.unit ht hr).lift (pow_dvd_pow _ (by omega))
  · have hn : (records b r J).Nonempty := by
      by_contra! he
      simp [he] at h
    obtain ⟨i, hi, he⟩ := exists_mem_eq_sup _ hn (score b r J)
    rw [max_eq_right h.le, he]
    exact t.record hi

end BoxMoments.Adelic.LocalFibre
