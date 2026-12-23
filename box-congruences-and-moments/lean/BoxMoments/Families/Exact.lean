module

public import BoxMoments.Families.Rigidity
public import BoxMoments.Families.Equations
public import BoxMoments.PathGeometry.Equations

/-!
# Producing the path-free chart in the identity case

Only one path-free point is required on each retained specialization.
A finite list of integral tests then supplies a principal open in the
generic fibre. On this open the same certificate works over any field,
including residue fields of positive characteristic.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial

namespace BoxMoments.Families

open Geometry Asymptotic LocalHeights Support

variable {ι : Type*} [Fintype ι] {S : Scale} {V : Fibre S ι} {K : ℕ}

omit [Fintype ι] in
theorem member {p : MvPolynomial ι S.source} (h : MvPolynomial.map S.reduce p ∈ V.ideal) :
    ∀ᶠ i in U, ∀ x, V.contains i x → eval x (specialize p i) = 0 := by
  by_contra hn
  have he : ∀ᶠ i in U, ∃ x, V.contains i x ∧ eval x (specialize p i) ≠ 0 := by
    apply Ultrafilter.frequently_iff_eventually.mp
    exact fun hf => hn (hf.mono fun _ hi x hx =>
      Classical.byContradiction fun ht => hi ⟨x,hx,ht⟩)
  obtain ⟨x,hx⟩ := Asymptotic.select he
  have ht := solution_germ x (hx.mono (fun _ h => h.1)) _ h
  obtain ⟨i,hi,h₀⟩ := (hx.and ((integral_germ x p).mp ht)).exists
  exact hi.2 h₀

variable (E : Encoding V)

def baseAt (i : ℕ) := (Int.castRingHom Geo).comp (eval (E.P.values i))

omit [Fintype ι] in
theorem exact_at (h : PathGeometry.Free V K) :
    ∀ᶠ i in U, ∃ x, V.contains i x ∧
      Rigid E.equation K (baseAt E i) (fun j => (x j:Geo)) := by
  filter_upwards [h] with i hi
  obtain ⟨x,hx,hh⟩ := hi
  refine ⟨x,hx,fun u hu h₀ he => hh u hu h₀ (fun f hf => ?_)⟩
  have ht := he ⟨f,hf⟩
  have eq : Polynomial.C.comp (baseAt E i) =
      (Int.castRingHom (Polynomial Geo)).comp (eval (E.P.values i)) := by
    simp only [baseAt,← RingHom.comp_assoc,
      show Polynomial.C.comp (Int.castRingHom Geo) = Int.castRingHom (Polynomial Geo)
        from Subsingleton.elim _ _]
  rw [eq] at ht
  rw [show specialize f i = _ from equations_at V E i ⟨f,hf⟩,eval₂_map]
  exact ht

structure Certificate (E : Encoding V) (K : ℕ) where
  D : Rectangle E.equation
  w : Expression E.P.k ι
  survives : MvPolynomial.map S.reduce (specializeBase E.P w) ∉ V.ideal
  test : w ∈ D.tests K

theorem certificate (h : PathGeometry.Free V K) : Nonempty (Certificate E K) := by
  classical
  have : Nonempty ι := ⟨V.varying.choose⟩
  let D := pack E.equation
  by_contra hn
  have hm : ∀ᶠ i in U, ∀ f ∈ D.tests K, ∀ x, V.contains i x →
      eval x (specialize (specializeBase E.P f) i) = 0 := by
    refine (eventually_all_finite (D.tests K).finite_toSet).mpr (fun f hf => member ?_)
    exact Classical.byContradiction (fun hh => hn ⟨D,f,hh,hf⟩)
  obtain ⟨i,hi,x,hx,hr⟩ := (hm.and (exact_at E h)).exists
  obtain ⟨f,hf,he⟩ := (D.criterion _ _).mp hr
  apply he
  have ht := congrArg (Int.castRingHom Geo) (hi f hf x hx)
  rw [specialize_base,map_zero,eval_map,← coe_eval₂Hom,map_eval₂Hom] at ht
  exact ht

theorem Certificate.rigid {E : Encoding V} (C : Certificate E K)
    {L : Type*} [Field L] (b : MvPolynomial (Fin E.P.k) ℤ →+* L) (x : ι → L)
    (h : eval₂Hom b x C.w ≠ 0) : Rigid E.equation K b x :=
  C.D.rigid b x C.test h

end BoxMoments.Families
