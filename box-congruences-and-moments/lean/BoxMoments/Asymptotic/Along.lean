module

public import BoxMoments.Asymptotic.Paths

/-!
# Moving paths on the generic plane relation
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BoxMoments.Curves

namespace BoxMoments.Asymptotic

section Hom

theorem base_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (φ : S →+* T) (ψ : R →+* S) (P : R[X][X]) :
    changeBase φ (changeBase ψ P) = changeBase (φ.comp ψ) P := by
  suffices (changeBase φ).comp (changeBase ψ) = changeBase (φ.comp ψ) from
    DFunLike.congr_fun this P
  ext <;> simp [changeBase]

theorem eval_limit (P : (ℕ → Geo)[X][X]) (x y : ℕ → Geo) :
    (changeBase takeLimit P).evalEval (takeLimit x) (takeLimit y) =
      takeLimit (fun i => (changeBase (atIndex i) P).evalEval (x i) (y i)) := by
  have hh : (fun i => (changeBase (atIndex i) P).evalEval (x i) (y i)) = P.evalEval x y := by
    funext i
    exact map_mapRingHom_evalEval (atIndex i) P x y
  rw [hh]
  exact map_mapRingHom_evalEval takeLimit P x y

end Hom

namespace Scale

variable (S : Scale)

abbrev toGeo : S.source →+* (ℕ → Geo) :=
  RingHom.pi fun i => (Int.castRingHom Geo).comp (S.read i)

theorem limit_base (P : S.source[X][X]) :
    changeBase takeLimit (changeBase S.toGeo P) = changeBase S.value P := by
  rw [base_comp]
  rfl

theorem fibre_base (P : S.source[X][X]) (i : ℕ) :
    changeBase (atIndex i) (changeBase S.toGeo P) =
      changeBase (Int.castRingHom Geo) (changeBase (S.read i) P) := by
  rw [base_comp,base_comp]
  rfl

theorem test (P : S.source[X][X]) (x y : ℕ → ℤ) :
    (changeBase S.value P).evalEval (liftInt x) (liftInt y) = 0 ↔
      ∀ᶠ i in U, (changeBase (S.read i) P).evalEval (x i) (y i) = 0 := by
  rw [← limit_base, liftInt_def,liftInt_def,eval_limit,limit_zero]
  apply eventually_congr
  exact Eventually.of_forall fun i => by
    rw [fibre_base]
    have h := map_mapRingHom_evalEval (Int.castRingHom Geo) (changeBase (S.read i) P) (x i) (y i)
    exact (congrArg (· = 0) h).to_iff.trans Int.cast_eq_zero

theorem guard (P : S.source[X][X]) (x : ℕ → ℤ) (j : ℕ) :
    ((changeBase S.value P).coeff j).eval (liftInt x) ≠ 0 ↔
      ∀ᶠ i in U, ((changeBase (S.read i) P).coeff j).eval (x i) ≠ 0 := by
  let R : S.source[X][X] := C (P.coeff j)
  have e {T : Type} [CommRing T] (φ : S.source →+* T) (w : T) :
      (changeBase φ R).evalEval w w = ((changeBase φ P).coeff j).eval w := by
    simp only [R,changeBase,coe_mapRingHom,map_C,evalEval_C,coeff_map]
  rw [← e S.value,Ne,test]
  simp only [e]
  push Not
  rfl

end Scale

namespace Plane

variable (F : Plane)

theorem generic_path (h : PlaneCount) {P : F.S.source[X][X]} {j : ℕ}
    (hp : ∀ᶠ z : F.Site in F.generic,
      (changeBase F.S.value P).evalEval (liftInt (F.x z)) (liftInt (F.y z)) = 0 ∧
      ((changeBase F.S.value P).coeff j).eval (liftInt (F.x z)) ≠ 0) :
    ∃ u v : Ambient[X], 0 < u.natDegree ∧ aevalAeval u v (changeBase F.S.value P) = 0 := by
  obtain ⟨_,hs⟩ := has_size P
  obtain ⟨K,hk⟩ := F.abundance h (fun i => hs.map (F.S.read i)) (j := j)
    (hp.mono fun z hz => ((F.S.test P _ _).mp hz.1).and ((F.S.guard P _ j).mp hz.2))
  rw [← F.S.limit_base P]
  apply moving_limit (D := K)
  simp_rw [F.S.fibre_base]
  exact hk

theorem along (h : PlaneCount) : Along (AlgebraicClosure F.S.ground)
    F.generic F.leftValue F.rightValue := by
  intro hx P hp he
  obtain ⟨d,hd,R,hr⟩ := F.S.clears.polynomial.polynomial P
  change changeBase F.S.value R =
    changeBase F.S.value (C (C d)) * changeBase F.S.ground.subtype P at hr
  have hid : changeBase F.S.value R = C (C (F.S.value d)) * extend Ambient P := by
    rw [hr]
    simp only [changeBase,coe_mapRingHom,map_C]
    rfl
  have hn : changeBase F.S.value R ≠ 0 :=
    hid.symm ▸ mul_ne_zero (C_ne_zero.mpr (C_ne_zero.mpr hd)) (extend_ne hp)
  have hu := (hx.map F.S.ground.subtype).avoid (leadingCoeff_ne_zero.mpr hn)
  have hm : ∀ᶠ z : F.Site in F.generic,
      (changeBase F.S.value R).evalEval (liftInt (F.x z)) (liftInt (F.y z)) = 0 := by
    filter_upwards [he] with z hz
    rw [hid,evalEval_mul]
    have hh := map_mapRingHom_evalEval F.S.ground.subtype P (F.leftValue z) (F.rightValue z)
    rw [hz,_root_.map_zero] at hh
    exact mul_eq_zero_of_right _ hh
  obtain ⟨u,v,hi,hv⟩ := F.generic_path h (j := (changeBase F.S.value R).natDegree) (hm.and hu)
  rw [hid,_root_.map_mul,aevalAeval_C,aeval_C,algebraMap_eq] at hv
  exact specialize _ hi ((mul_eq_zero.mp hv).resolve_left (C_ne_zero.mpr hd))

end Plane

end BoxMoments.Asymptotic
