module

public import BoxMoments.Pullbacks.Family
public import BoxMoments.Pullbacks.Least
public import BoxMoments.MapSpaces.ClusterMaps
public import BoxMoments.Relative.Paths

/-!
# The witness ideal after specialization to a curve

The shared pole divisor contains the coefficient poles just once.
Restriction of the normalized local generators of each cleared ideal
to the curve identifies its order with the least witness order plus
the prescribed multiple of this same pole divisor.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pullbacks.Paths

open Geometry Asymptotic Support Relative Poles Sections Systems

variable {ι : Type*} [Fintype ι] {r K N : ℕ}
    {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V}
    {G : Relative.Chart D r (Systems.tests Λ hz)} {pairs : FixedPair → Prop}
    {R : Resolution pairs G} {A : Relative.Paths.Graphs R K N} {c : Dual R.B.dim}

abbrev index (D : Families.Patch V) (Λ : Finset (ι → ℕ)) :
    Entries Λ → Relative.Base D (Entries Λ) := Sum.inr

def orders (W : Spread R A.C c) (p : W.field.α) (j : Fin r) (b : ↥(Witness.tests Λ K)) :
    WithTop ℤ :=
  (W.U.C.place p).v (Cluster.params (W.U.z ∘ index D Λ) (W.U.x j) b.val) +
    ↑((Relative.degree (Witness.tests Λ K):ℤ) * W.pull.ord p (Relative.Paths.Orders.poles A.C))

structure Curve (A : Relative.Paths.Graphs R K N) (c : Dual R.B.dim) where
  W : Spread R A.C c
  active : ∀ j l, Cluster.value (W.U.z ∘ index D Λ) l (W.U.x j) ≠ 0
  cleared : ∀ p j, Nonempty (Principal (W.U.C.place p) (orders W p j)
    (W.pull.ord p (A.J.J K j)))
  resolved : Resolved W.U.C W.pull A.Z.F (Relative.Paths.allowance A.J K N)
  maps : ∀ n, Family W A.Z.F n
  graph : ∀ n j l, (maps n).Graph (A.Z.Z (j,l))
    (fun y => Cluster.value ((maps n).M.z y ∘ index D Λ) l ((maps n).M.x y j))

namespace Curve

variable (Y : Curve A c)

theorem rows : MapSpaces.Paths.Active Y.W.U (index D Λ) := ⟨hz,Y.active⟩

abbrev contacts := Y.W.pull.eff A.Z.F

abbrev base := MapSpaces.Paths.base Y.rows Y.contacts K N

theorem poles (p) :
    Y.W.pull.eff (Relative.Paths.Orders.poles A.C) p =
      MapSpaces.Paths.poles Y.W.U (index D Λ) p := by
  let H := fun a : Fin r × ι => A.C.H a.1 a.2
  let Z := fun b : Entries Λ => A.C.Z (.inr b)
  have hH : ∀ i, 0 ≤ H i := fun _ => A.C.nonnegative _
  have hZ : ∀ i, 0 ≤ Z i := fun _ => A.C.nonnegative _
  change Y.W.pull.eff ((∑ i, H i) + ∑ i, Z i) p = _
  rw [Y.W.pull.add (sum_nonneg (fun i _ => hH i)) (sum_nonneg (fun i _ => hZ i)),
    Y.W.pull.sum _ H hH,Y.W.pull.sum _ Z hZ,add_apply,sum_apply,
    sum_apply]
  simp only [H,Z,Y.W.site,Y.W.shared,MapSpaces.Paths.poles,index]

theorem site (p j) :
    Y.W.pull.ord p (A.J.J K j) = MapSpaces.Paths.J Y.rows K p j := by
  obtain ⟨B⟩ := Y.cleared p j
  have hp := Y.W.pull.read (Relative.Paths.Orders.nonnegative A.C) p
  rw [Y.poles] at hp
  exact (B.shift (Y.W.U.T p) (MapSpaces.Paths.detected Y.rows K j)).trans
    (by rw [← hp]; rfl)

end Curve

end BoxMoments.Pullbacks.Paths
