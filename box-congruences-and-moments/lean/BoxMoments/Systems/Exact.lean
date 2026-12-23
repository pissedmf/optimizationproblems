module

public import BoxMoments.Systems.Identity
public import BoxMoments.Systems.Normalize
public import BoxMoments.Systems.Transfer

/-!
# From a large modulus to exact equations in characteristic zero

The equations are independent of the chosen site. Rigidity in
characteristic zero is a consequence of local rigidity at one
prime dividing the modulus. No restriction on its exponent is needed.
-/

@[expose] public section

noncomputable section

open Finset Polynomial IsLocalRing

namespace BoxMoments.Systems

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
  {q K M : ℕ} {x : ι → ℤ} {v c : Entries Λ → ℤ}

def Exact (Λ : Finset (ι → ℕ)) (K : ℕ) (v : Entries Λ → ℤ) (x : ι → ℤ) : Prop :=
  (∀ j, evaluate Λ v j x = 0) ∧
  ∀ u : ι → Polynomial (AlgebraicClosure ℚ), (∀ i, (u i).natDegree ≤ K) →
    (∀ i, (u i).eval 0 = (x i : AlgebraicClosure ℚ)) →
    (∀ j, evaluate Λ v j u = 0) → ∀ i, (u i).natDegree = 0

theorem descent {d : ℤ} (hd : d ≠ 0) (hlt : d.natAbs < q)
    (h : Rigid Λ q K c x)
    (ht : ∀ (V : ValuationSubring (AlgebraicClosure ℚ)) (z : ι → Polynomial V),
      (∀ j, evaluate Λ v j z = 0) → ∀ j, (q : Polynomial V) ∣ d * evaluate Λ c j z)
    (u : ι → Polynomial (AlgebraicClosure ℚ)) (hu : ∀ i, (u i).natDegree ≤ K)
    (hx : ∀ i, (u i).eval 0 = (x i : AlgebraicClosure ℚ)) (he : ∀ j, evaluate Λ v j u = 0) :
    ∀ i, (u i).natDegree = 0 := by
  by_contra hn
  obtain ⟨p,V,hp,hpq,hV,hy⟩ := residual (AlgebraicClosure ℚ) hd hlt
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,t,ha,⟨j,hj⟩,hu'⟩ := normalize V x u hu hx hn
  have hv (k : Λ) : evaluate Λ v k (Path.paths a) = 0 := by
    apply Polynomial.map_injective V.subtype Subtype.val_injective
    rw [Polynomial.map_zero]
    have he' : mapRingHom V.subtype ∘ Path.paths a = compRingHom (C t * X) ∘ u := funext hu'
    exact (evaluate_map (mapRingHom V.subtype) v k _).trans (by
      rw [he',← evaluate_map,he,_root_.map_zero])
  apply transfer hpq h (residue V ∘ a)
  · intro i
    simp [ha]
  · exact ⟨j,(congrArg (residue V) hj).trans (_root_.map_one _)⟩
  intro k
  rw [← evaluate_paths]
  exact hy _ (ht V _ hv k)

def size (Λ : Finset (ι → ℕ)) (M : ℕ) := M ^ Λ.sup (fun e => ∑ i, e i)

theorem monomials_bound (Λ : Finset (ι → ℕ)) (hM : 1 ≤ M) (h : ∀ i, (x i).natAbs ≤ M)
    (j : Λ) : (monomials Λ x j).natAbs ≤ size Λ M := by
  change Int.natAbsHom (∏ i, x i ^ j.val i) ≤ _
  rw [map_prod]
  apply le_trans (b := ∏ i, M ^ j.val i)
  · apply prod_le_prod
    intro i _
    rw [map_pow]
    exact Nat.pow_le_pow_left (h i) _
  rw [prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right hM (le_sup j.property)

theorem size_bound (hM : Λ.card.factorial ≤ M) :
    bound Λ (size Λ M) ≤ M ^ Path.complexity Λ := by
  rw [bound,Fintype.card_coe,size,← pow_mul,Path.complexity,pow_add,pow_one,
    Nat.mul_comm (Λ.sup _)]
  exact Nat.mul_le_mul_right _ hM

theorem exact_equations {E : Finset (ι → ℤ)} (hM : Λ.card.factorial ≤ M)
    (hm : ∀ x ∈ E, ∀ i, (x i).natAbs ≤ M) (hq : M ^ Path.complexity Λ < q)
    (hc : ∀ x ∈ E, (∀ j, evaluate Λ c j (fun i => (x i : ZMod q)) = 0) ∧ Rigid Λ q K c x) :
    ∃ v : Entries Λ → ℤ, (∀ k, (v k).natAbs ≤ M ^ Path.complexity Λ) ∧
      ∀ x ∈ E, Exact Λ K v x := by
  let s := monomials Λ '' (E : Set (ι → ℤ))
  have h1 := (Nat.factorial_pos Λ.card).trans_le hM
  have hB : 1 ≤ size Λ M := Nat.one_le_pow _ _ h1
  obtain ⟨D⟩ := frame hB s (by
    rintro _ ⟨x,hx,rfl⟩ j
    exact monomials_bound Λ h1 (hm x hx) j)
  refine ⟨fun k => D.eqs k.1 k.2, fun _ => (D.small_eqs hB _ _).trans (size_bound hM),?_⟩
  intro x hx
  have ht := ((det_bound D.small).trans (size_bound hM)).trans_lt hq
  refine ⟨D.solved ⟨x,hx,rfl⟩,descent D.det ht (hc x hx).2 ?_⟩
  intro V z hz j
  apply D.dvd _ _ hz
  rintro _ ⟨y,hy,rfl⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [evaluate,linear,monomials] using (hc y hy).1 j

end BoxMoments.Systems
