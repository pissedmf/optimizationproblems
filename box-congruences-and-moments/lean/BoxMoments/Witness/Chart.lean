module

public import BoxMoments.Witness.Closed

/-!
# Affine charts of nonconstant polynomial paths

Each chart inverts one coefficient of positive index. The equations
in this file cut out the paths themselves. Their contraction to the
parameter ring cuts out the closure of the chart image.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Witness

variable {ι R : Type*} [Fintype ι] [CommRing R] {Λ : Finset (ι → ℕ)} {K : ℕ}

abbrev Chart (Λ : Finset (ι → ℕ)) (K : ℕ) :=
  MvPolynomial (Option (Path.Slots ι K)) (Base Λ)
abbrev Targets (Λ : Finset (ι → ℕ)) := Unit ⊕ ι ⊕ Λ × ℕ

def table (Λ : Finset (ι → ℕ)) (K : ℕ) : Path.Slots ι K → Chart Λ K :=
  fun s => X (some s)

def equations (Λ : Finset (ι → ℕ)) (s : Index ι K) : Targets Λ → Chart Λ K
  | .inl _ => 1 - X none * table Λ K (s.1,s.2.succ)
  | .inr (.inl i) => table Λ K (i,0) - point C i
  | .inr (.inr (j,n)) => (eqn C j (Path.paths (table Λ K))).coeff n

def ideal (Λ : Finset (ι → ℕ)) (s : Index ι K) : Ideal (Chart Λ K) :=
  Ideal.span (Set.range (equations Λ s))

def input (φ : Base Λ →+* R) (a : Path.Slots ι K → R) (w : R) : Chart Λ K →+* R :=
  eval₂Hom φ (fun t => t.elim w a)

omit [Fintype ι] in
theorem input_comp (φ : Base Λ →+* R) (a : Path.Slots ι K → R) (w : R) :
    (input φ a w).comp C = φ := RingHom.ext fun _ => eval₂Hom_C ..

omit [Fintype ι] in
theorem input_table (φ : Base Λ →+* R) (a : Path.Slots ι K → R) (w : R) :
    input φ a w ∘ table Λ K = a := by
  funext i
  simp [input,table]

theorem value (φ : Chart Λ K →+* R) (s : Index ι K) (j : Λ) (n : ℕ) :
    φ (equations Λ s (.inr (.inr (j,n)))) =
      (eqn (φ.comp C) j (Path.paths (φ ∘ table Λ K))).coeff n := by
  rw [equations,← Polynomial.coeff_map,map_at]

theorem contains_iff (φ : Chart Λ K →+* R) (s : Index ι K) :
    ideal Λ s ≤ RingHom.ker φ ↔
      Solution (φ.comp C) (φ ∘ table Λ K) ∧ φ (X none) * φ (table Λ K (s.1,s.2.succ)) = 1 := by
  rw [ideal,Ideal.span_le,Set.range_subset_iff]
  simp only [SetLike.mem_coe,RingHom.mem_ker]
  constructor
  · intro h
    refine ⟨⟨fun i => ?_,fun j => ?_⟩,?_⟩
    · have hh := h (.inr (.inl i))
      rw [equations,map_sub,sub_eq_zero] at hh
      exact hh
    · ext n
      rw [Polynomial.coeff_zero,← value φ s]
      exact h _
    have hh := h (.inl ())
    rw [equations,map_sub,map_one,map_mul,sub_eq_zero] at hh
    exact hh.symm
  rintro ⟨h,h'⟩ (_|i|⟨j,n⟩)
  · rw [equations,map_sub,map_one,map_mul,h',sub_self]
  · rw [equations,map_sub,sub_eq_zero]
    exact h.initial i
  rw [value,h.roots,Polynomial.coeff_zero]

theorem projects {M : Type*} [Field M] [IsAlgClosed M] {φ : Base Λ →+* M} (s : Index ι K)
    (h : (ideal Λ s).comap C ≤ RingHom.ker φ) : Admits φ K := by
  have := RingHom.ker_isPrime φ
  obtain ⟨Q,hQ,hp,hl⟩ := Ideal.exists_ideal_comap_le_prime _ _ h
  obtain ⟨ψ,hψ⟩ := geometric Q
  rw [← hψ] at hQ hl
  obtain ⟨ha,hb⟩ := (contains_iff _ _).mp hQ
  apply closed (f := ψ.comp C) hl
  refine ⟨_,ha,s,?_⟩
  exact right_ne_zero_of_mul_eq_one hb

end BoxMoments.Witness
