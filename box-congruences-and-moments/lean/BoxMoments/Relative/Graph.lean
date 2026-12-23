module

public import BoxMoments.Relative.Open

/-!
# The common affine chart of the graph closure

Use one projective line for each coordinate and each prescribed
evaluation. The chart with second coordinate one in every factor
is the graph cut out by the equations below. Projection to the
original family is an isomorphism on this chart.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Relative.Prepared

open Asymptotic Geometry Families LocalHeights Support

variable {ι κ L : Type*} [Fintype κ]
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V} {r : ℕ}
    {T : Tests ι κ L} (P : Prepared D r T)

abbrev Index (D : Families.Patch V) (r : ℕ) (κ L : Type*) :=
  D.E.P.Variables r ι κ ⊕ Fin r × L

def functions : Index D r κ L → P.M.R :=
  Sum.elim (fun i => P.M.A.q (X i))
    (fun a => P.M.A.poly (testAt D.E.P T a.1 a.2))

abbrev Graph := MvPolynomial (Index D r κ L) P.M.R

def graph : Ideal P.Graph :=
  Ideal.span (Set.range fun i => X i - C (P.functions i))

theorem graph_eq : P.graph = RingHom.ker (eval P.functions) := by
  apply le_antisymm
  · rw [graph,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [_root_.map_sub,eval_X,eval_C,sub_self]
  let q := Ideal.Quotient.mk P.graph
  have he : q = (q.comp C).comp (eval P.functions) := by
    apply ringHom_ext
    · intro a
      rw [RingHom.comp_apply,eval_C]
      rfl
    intro i
    rw [RingHom.comp_apply,eval_X,RingHom.comp_apply]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i,rfl⟩)
  intro f hf
  rw [RingHom.mem_ker] at hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q f = 0
  rw [he,RingHom.comp_apply,hf,map_zero]

theorem graph_prime : P.graph.IsPrime := by
  rw [graph_eq]
  exact RingHom.ker_isPrime _

def projection : (P.Graph ⧸ P.graph) ≃+* P.M.R :=
  (Ideal.quotEquivOfEq P.graph_eq).trans
    (RingHom.quotientKerEquivOfSurjective (fun x => ⟨C x,eval_C x⟩))

theorem projection_mk (p : P.Graph) :
    P.projection (Ideal.Quotient.mk P.graph p) = eval P.functions p := rfl

theorem recover (i : Index D r κ L) :
    P.projection (Ideal.Quotient.mk P.graph (X i)) = P.functions i := eval_X _

end BoxMoments.Relative.Prepared
