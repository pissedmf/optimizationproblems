module

public import BoxMoments.Pullbacks.Witness

/-!
# Reading the clustered path list on each covering curve

The allowance on the original map determines the residual degree.
Every term of the comparison therefore comes from the data on that
one curve. Amplification uses a separate calculation on the universal
family for each power, keeping only the common contact condition.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pullbacks.Paths

open Geometry Asymptotic Support Relative Poles Sections Systems PathGeometry

variable {ι : Type*} [Fintype ι] {r K N : ℕ}
    {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V}
    {G : Relative.Chart D r (Systems.tests Λ hz)} {pairs : FixedPair → Prop}
    {R : Resolution pairs G} {A : Relative.Paths.Graphs R K N} {c : Dual R.B.dim}

namespace Curve

variable (Y : Curve A c)

theorem allowance (p) :
    Y.W.pull.eff (Relative.Paths.allowance A.J K N) p =
      N * MapSpaces.Paths.allowance Y.rows K p := by
  rw [Relative.Paths.allowance,Y.W.pull.scale _ (A.J.positive K),smul_apply,
    smul_eq_mul,Relative.Paths.Orders.A,Y.W.pull.add (Relative.Paths.Orders.nonnegative _)
      (sum_nonneg (fun i _ => A.J.effective K i)),
    Y.W.pull.sum _ _ (A.J.effective K),add_apply,sum_apply,Y.poles]
  simp only [MapSpaces.Paths.allowance,Y.W.pull.atPoint,Y.site]

theorem degree (j : Fin r) :
    c (R.B.classes (Relative.Paths.E A)) = (Y.base.site j).data.reduced N := by
  rw [Relative.Paths.E,Y.W.degree _ (residual_pos _ _),
    Y.resolved.degree Y.W.U.T A.Z.nonnegative (Relative.Paths.allowance_nonnegative _ _ _),
    Nat.cast_sum,Cluster.Data.reduced]
  apply sum_congr rfl
  intro i _
  rw [Y.allowance]
  rfl

theorem weighted (j : Labels Λ r) :
    c (∑ i, (j.2.val i:ℝ) • R.B.classes (A.C.H j.1 i)) =
      Cluster.weight j.2.val (Y.base.site j.1).data.heights := by
  rw [map_sum,Cluster.weight]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,Y.W.coordinate]
  rfl

theorem degrees (ρ : ℚ) :
    (Relative.Paths.list A ρ).classes.degrees c = Y.base.classes ρ := by
  funext i
  cases i with
  | none =>
    change c (A.C.initial R.F + correction ι K r • R.B.classes A.Z.F) = _
    rw [map_add,Y.W.initial,map_smul,smul_eq_mul,Y.W.degree _ A.Z.nonnegative]
    rfl
  | some j =>
    change c ((∑ i, (j.2.val i:ℝ) • R.B.classes (A.C.H j.1 i)) -
        (1-(ρ:ℝ)) • R.B.classes (Relative.Paths.E A)) = _
    rw [map_sub,map_smul,smul_eq_mul,Y.weighted,Y.degree j.1]
    rfl

theorem lifted (n : ℕ) : Nonempty (Y.base.Amplified n) := by
  refine ⟨MapSpaces.Paths.amplified Y.rows K N (Y.maps n).common ?_⟩
  intro y j l p
  exact (Y.maps n).below (minimum_le A.Z.Z (j,l)) (Y.graph n j l) y p

end Curve

def Curves (A : Relative.Paths.Graphs R K N) := ∀ c ∈ R.B.covering, Nonempty (Curve A c)

theorem reductions (h : Curves A) (ρ : ℚ) :
    Deformations.ClusterReductions Λ K N ρ r (Relative.Paths.list A ρ).classes.numerical := by
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨Y⟩ := h c hc
  exact ⟨Y.base,Y.degrees ρ,Y.lifted⟩

end BoxMoments.Pullbacks.Paths
