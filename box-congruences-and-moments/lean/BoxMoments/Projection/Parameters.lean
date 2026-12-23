module

public import BoxMoments.Projection.Extraction

/-!
# A uniform bound for the integer parameters

If two parameters give distinct integer pairs, their difference divides
a nonzero coordinate difference. This avoids a restriction to monotone
intervals and retains every projected point.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch.PlanarPiece

variable {E : SiteSet} {T : TestList} {d H K : ℕ} (W : PlanarPiece E T d)

theorem diameter (ht : 0 < max H K)
    (h : Spread E Prod.fst H) (h' : Spread E Prod.snd K) :
    Spread W.nodes id (max H K) := by
  intro x hx y hy
  by_cases he : x = y
  · simpa [he] using ht
  have hn : param W.P W.Q x ≠ param W.P W.Q y := fun e => he (W.inj hx hy e)
  by_cases hp : W.P.eval x = W.P.eval y
  · have hq : W.Q.eval x ≠ W.Q.eval y := fun eq => hn (Prod.ext hp eq)
    have hd := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hq))
      (Int.natAbs_dvd_natAbs.mpr (sub_dvd_eval_sub x y W.Q))
    exact (hd.trans_lt (h' _ (W.point x hx) _ (W.point y hy))).trans_le (le_max_right _ _)
  have hd := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hp))
    (Int.natAbs_dvd_natAbs.mpr (sub_dvd_eval_sub x y W.P))
  exact (hd.trans_lt (h _ (W.point x hx) _ (W.point y hy))).trans_le (le_max_left _ _)

theorem reindex (a : ℤ) :
    ∃ V : PlanarPiece E T d, V.nodes = W.nodes.image (fun x => x-a) ∧
      ∀ x : ℤ, param V.P V.Q (x-a) = param W.P W.Q x := by
  let φ := compRingHom (X+C a)
  have he (x : ℤ) : param (φ W.P) (φ W.Q) (x-a) = param W.P W.Q x := by
    change param (W.P.comp (X+C a)) (W.Q.comp (X+C a)) _ = _
    simp only [param,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel]
  refine ⟨⟨φ W.P,φ W.Q,W.nodes.image (fun x => x-a),?_,?_,?_,?_,?_⟩,rfl,he⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [he]
    exact W.point u hu
  · intro x hx y hy h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [he,he] at h
    exact congrArg (fun z => z-a) (W.inj hu hv h)
  · change (W.P.comp (X+C a)).natDegree ≤ d
    simpa only [natDegree_comp,natDegree_X_add_C,mul_one] using W.first
  · change (W.Q.comp (X+C a)).natDegree ≤ d
    simpa only [natDegree_comp,natDegree_X_add_C,mul_one] using W.second
  intro t ht
  have h := map_dvd φ (identity_dvd.mp (W.equations t ht))
  rw [map_natCast,map_substitute] at h
  exact identity_dvd.mpr h

theorem bounded (hu : 0 < H)
    (h : Spread E Prod.fst H) (h' : Spread E Prod.snd K) :
    ∃ V : PlanarPiece E T d, V.nodes.card = W.nodes.card ∧
      (∀ y ∈ V.nodes, 0 < y ∧ y ≤ (max H K:ℕ)) ∧
      V.nodes.image (param V.P V.Q) = W.nodes.image (param W.P W.Q) := by
  obtain ⟨a,ha⟩ := (W.diameter (lt_max_iff.mpr (Or.inl hu)) h h').enclose
  obtain ⟨V,hV,he⟩ := W.reindex a
  refine ⟨V,?_,?_,?_⟩
  · rw [hV,card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)]
  · rw [hV]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hh := mem_interval.mp (ha x hx)
    simp only [id] at hh
    omega
  rw [hV,image_image]
  exact image_congr (fun x _ => he x)

end BoxMoments.Patch.PlanarPiece
