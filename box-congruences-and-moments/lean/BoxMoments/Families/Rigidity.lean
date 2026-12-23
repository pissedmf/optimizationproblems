module

public import BoxMoments.Families.Rectangle

/-!
# Polynomial tests for path rigidity in relative systems

The obstruction ideal for a square system can be evaluated at the
polynomial coefficient table itself. This produces a fixed finite
list of tests in the base variables and a single site's coordinates.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Families

variable {ι J A L : Type*} [CommRing A] [Field L] {K : ℕ}

def Rigid (Q : J → MvPolynomial ι A) (K : ℕ) (b : A →+* L) (x : ι → L) :=
  ∀ u : ι → Polynomial L, (∀ j, (u j).natDegree ≤ K) → (∀ j, (u j).eval 0 = x j) →
    (∀ i, eval₂Hom (Polynomial.C.comp b) u (Q i) = 0) → ∀ j, (u j).natDegree = 0

namespace Rectangle

variable [Fintype ι] {Q : J → MvPolynomial ι A} (D : Rectangle Q)

def universal : Witness.Base D.Λ →+* MvPolynomial ι A :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (C ∘ D.c) X)

def input (b : A →+* L) (x : ι → L) := (eval₂Hom b x).comp D.universal

theorem point (b : A →+* L) (x : ι → L) (i : ι) :
    Witness.point (D.input b x) i = x i := by
  simp [Witness.point,input,universal]

theorem roots (b : A →+* L) (x : ι → L) (u : ι → Polynomial L) :
    (∀ j, Witness.eqn (D.input b x) j u = 0) ↔
      ∀ i, eval₂Hom (Polynomial.C.comp b) u (Q i) = 0 := by
  rw [← D.common]
  simp [Witness.eqn,Witness.coeff,input,universal]

theorem avoids (b : A →+* L) (x : ι → L) :
    Rigid Q K b x ↔ ¬ Witness.Admits (D.input b x) K := by
  constructor
  · rintro h ⟨a,ha,j,hj⟩
    apply hj
    apply (Path.paths_constant _ j.1).mp _ j.2
    apply h _ (Path.paths_degree a) _ ((D.roots _ _ _).mp ha.roots)
    intro i
    rw [← Polynomial.coeff_zero_eq_eval_zero,show 0 = (0 : Fin (K+1)).val from rfl,
      Path.paths_coeff,ha.initial,D.point]
  intro h u hu hx he
  by_contra hn
  obtain ⟨j,hj⟩ := Systems.slots_nonzero u hu hn
  apply h
  refine ⟨fun s => (u s.1).coeff s.2.val,⟨?_,?_⟩,j,hj⟩
  · intro i
    rw [D.point,Fin.val_zero,Polynomial.coeff_zero_eq_eval_zero,hx]
  rw [Path.paths_surjective u hu]
  exact (D.roots _ _ _).mpr he

def tests (K : ℕ) : Finset (MvPolynomial ι A) := by
  classical
  exact (Witness.tests D.Λ K).image D.universal

theorem criterion [IsAlgClosed L] (b : A →+* L) (x : ι → L) :
    Rigid Q K b x ↔ ∃ f ∈ D.tests K, eval₂Hom b x f ≠ 0 := by
  classical
  rw [D.avoids,Witness.criterion]
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨D.universal f,Finset.mem_image_of_mem _ hf,he⟩
  rintro ⟨f,hf,he⟩
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  exact ⟨g,hg,he⟩

theorem rigid (b : A →+* L) (x : ι → L) {f} (hf : f ∈ D.tests K)
    (he : eval₂Hom b x f ≠ 0) : Rigid Q K b x := by
  classical
  rw [D.avoids]
  intro h
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  have hm : g ∈ Witness.obstruction D.Λ K := by
    rw [← Witness.generates]
    exact Ideal.subset_span hg
  exact he (RingHom.mem_ker.mp (Witness.vanishes h hm))

end Rectangle

end BoxMoments.Families
