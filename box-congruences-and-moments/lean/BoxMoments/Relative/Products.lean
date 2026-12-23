module

public import BoxMoments.PathGeometry.Movement
public import BoxMoments.Relative.Allowance
public import BoxMoments.Birational.Unit
public import BoxMoments.Relative.Nested

/-!
# Generators of the witness product on the affine chart

One word selects one witness for each site in each of N factors.
The second principalization uses the row evaluations together with
all words. On a clean residue class the same successful choice can
be repeated, giving an explicit unit of the second ideal.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Relative.Paths

open Geometry Asymptotic Systems PathGeometry Birational

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V} {r N K : ℕ}
    {G : Relative.Chart D r (Systems.tests Λ hz)} {B : Polarized G}

abbrev Word (Λ : Finset (ι → ℕ)) (K r N : ℕ) :=
  Fin N → Fin r → ↥(Witness.tests Λ K)

def rows (z : G.Point) (a : Labels Λ r) := evaluate Λ z.c a.2 (z.x a.1)

def product (z : G.Point) (w : Word Λ K r N) : ℤ :=
  ∏ l, ∏ i, Witness.specialize z.c (z.x i) (w l i).val

def joined (K N : ℕ) (z : G.Point) : (Labels Λ r ⊕ Word Λ K r N) → ℤ :=
  Sum.elim (rows z) (product z)

theorem unit (N : ℕ) {p : ℕ} (hp : p.Prime) (z : G.Point)
    (h : clean K z.x z.c p) : Metrics.HasUnit p (joined K N z) := by
  classical
  choose b hb he using h
  let w : Word Λ K r N := fun _ i => ⟨b i,hb i⟩
  refine ⟨Sum.inr w,?_⟩
  change ¬p ∣ (∏ l, ∏ i, Witness.specialize z.c (z.x i) (w l i).val).natAbs
  change ¬p ∣ Int.natAbsHom _
  rw [map_prod,hp.prime.dvd_finsetProd_iff]
  rintro ⟨l,_,hl⟩
  rw [map_prod,hp.prime.dvd_finsetProd_iff] at hl
  obtain ⟨i,_,hi⟩ := hl
  exact he i hi

def allowance {C : Coordinates B} (J : Orders C) (K N : ℕ) := N • J.A K

theorem allowance_nonnegative {C : Coordinates B} (J : Orders C) (K N : ℕ) :
    0 ≤ allowance J K N := smul_nonneg (Nat.zero_le _) (J.positive K)

structure Ideals {C : Coordinates B} (J : Orders C)
    (Z : Zeros B (rows (G := G))) (K N : ℕ) where
  original : Generators ((differenceSection B Z.F (allowance J K N)).product
      (nestedSection (B := B) Z.nonnegative (allowance_nonnegative J K N)))
    (fun _ _ => True) (rows (G := G))
  added : Generators (nestedSection (B := B) Z.nonnegative (allowance_nonnegative J K N))
    (fun _ _ => True) (joined K N (G := G))

variable {C : Coordinates B} {J : Orders C} {Z : Zeros B (rows (G := G))}

def Ideals.frames (A : Ideals J Z K N) (hr : 3 ≤ r) :
    Metrics.Frames (differenceSection B Z.F (allowance J K N)).norm
      (fun p z => clean K z.x z.c p) (rows (G := G)) := by
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  have : Nonempty Λ := ⟨⟨0,hz⟩⟩
  exact Metrics.remove_unit A.original.frames A.added.frames (fun _ hp => unit N hp)

end BoxMoments.Relative.Paths
