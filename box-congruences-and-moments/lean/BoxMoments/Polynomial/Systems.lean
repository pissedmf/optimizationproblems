module

public import BoxMoments.Counting.PathEndpoint

/-!
# Polynomial systems on arbitrary support windows

A system given as multivariate polynomials can be fed directly into the
path estimate. The simplex example controls the largest monomial by a
power of a single length.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Grid

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

def array (P : MvPolynomial ι R) : Coeff ι R :=
  fun e => P.coeff (Finsupp.equivFunOnFinite.symm e)

def Supported (Λ : Finset (ι → ℕ)) (P : MvPolynomial ι R) :=
  ∀ e, array P e ≠ 0 → e ∈ Λ

theorem poly_array {Λ : Finset (ι → ℕ)} {P : MvPolynomial ι R} (h : Supported Λ P) :
    poly Λ (array P) = P := by
  ext m
  obtain ⟨e, rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective m
  rw [coeff_poly]
  split_ifs with he
  · rfl
  · exact (of_not_not (fun hn => he (h e hn))).symm

theorem value_array {Λ : Finset (ι → ℕ)} {P : MvPolynomial ι R} (h : Supported Λ P)
    (φ : R →+* S) (x : ι → S) :
    value Λ (array P) φ x = eval₂Hom φ x P := by
  rw [← eval_poly, poly_array h]

def simplex (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  (rect (fun _ : ι => d)).filter (fun e => ∑ i, e i ≤ d)

theorem mem_simplex {e : ι → ℕ} {d : ℕ} : e ∈ simplex ι d ↔ ∑ i, e i ≤ d := by
  rw [simplex, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_rect.mpr fun i =>
    (single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h, h⟩⟩

theorem simplex_window {d : ℕ} (hd : 0 < d) : Path.Window (simplex ι d) := by
  constructor
  · exact fun _ he _ hf => mem_simplex.mpr
      ((sum_le_sum (fun i _ => hf i)).trans (mem_simplex.mp he))
  · intro i
    rw [mem_simplex, sum_eq_single_of_mem i (mem_univ _)]
    · simpa using (show 1 ≤ d from hd)
    · exact fun j _ hj => Pi.single_eq_of_ne hj _

theorem simplex_supported {P : MvPolynomial ι R} {d : ℕ} (hd : P.totalDegree ≤ d) :
    Supported (simplex ι d) P := by
  intro e he
  have h := le_totalDegree (mem_support_iff.mpr (show P.coeff _ ≠ 0 from he))
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact mem_simplex.mpr (h.trans hd)

theorem simplex_fits {d : ℕ} {L Q : ℝ} (hl : 1 ≤ L) (h : L^d ≤ Q) :
    Path.Fits (simplex ι d) (fun _ => L) Q := by
  intro e he
  rw [budget, prod_pow_eq_pow_sum]
  exact (pow_le_pow_right₀ hl (mem_simplex.mp he)).trans h

end BoxMoments.Grid

namespace BoxMoments.Path

open Grid

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q K : ℕ} {Λ : Finset (ι → ℕ)}

def system (F : List (MvPolynomial ι (ZMod q))) : Systems ι q :=
  fun _ => F.map array

theorem system_good (F : List (MvPolynomial ι (ZMod q))) (x : ι → ℤ)
    (hs : ∀ P ∈ F, Supported Λ P)
    (hx : ∀ P ∈ F, eval (fun i => (x i : ZMod q)) P = 0)
    (hr : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∣ q) (u : ι → Polynomial (AlgebraicClosure (ZMod p))),
      (∀ i, (u i).natDegree ≤ K) →
      (∀ i, (u i).eval 0 = (x i : AlgebraicClosure (ZMod p))) →
      (∀ P ∈ F, eval₂Hom (Polynomial.C.comp (reduce hp)) u P = 0) →
      ∀ i, (u i).natDegree = 0) :
    Good Λ (system F) K x := by
  constructor
  · intro p _ _ g hg
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hg
    rw [value_array (hs _ hP)]
    let φ := ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p))
    have he : φ.comp (eval (fun i => (x i : ZMod q))) =
        eval₂Hom φ (fun i => (x i : ZMod (p ^ q.factorization p))) := by
      ext <;> simp
    exact ((congrArg (fun f => f P) he.symm).trans
      ((congrArg φ (hx P hP)).trans (map_zero φ)))
  · intro p inst hp u hu he hf
    refine hr p hp u hu he fun P hP => ?_
    rw [← value_array (hs P hP)]
    exact hf _ (List.mem_map_of_mem hP)

end BoxMoments.Path
