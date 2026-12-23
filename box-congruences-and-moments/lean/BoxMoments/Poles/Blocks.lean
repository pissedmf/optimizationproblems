module

public import BoxMoments.Poles.Normalize
public import BoxMoments.Poles.Specialize

/-!
# A boundary point of a product of affine spaces

Every infinite set of tuples has a point at infinity on its closure in
the product of the projective completions. Each factor is normalized
separately so that finite specializations can be distinguished from
escaping coordinates.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Poles

variable {ι k : Type*} [Field k] {n : ι → ℕ}

abbrev Vector (n : ι → ℕ) (k : Type*) := ∀ i, Fin (n i) → k

abbrev Slots (n : ι → ℕ) := Σ i, Option (Fin (n i))

def scaled (x : Vector n k) (s : ι → k) : Slots n → k
  | ⟨i,none⟩ => s i
  | ⟨i,some j⟩ => s i * x i j

def den (y : Slots n → k) (i : ι) := y ⟨i,none⟩

def num (y : Slots n → k) : Vector n k := fun i j => y ⟨i,some j⟩

structure Limit (S : Set (Vector n k)) (y : Slots n → k) : Prop where
  marked : ∀ i, ∃ j, y ⟨i,j⟩ = 1
  infinity : ∃ i, den y i = 0
  relations : ∀ P : MvPolynomial (Slots n) k,
    (∀ x ∈ S, ∀ s, eval (scaled x s) P = 0) → eval y P = 0

variable [Fintype ι] {S : Set (Vector n k)}

omit [Field k] in
theorem varies (h : S.Infinite) :
    ∃ i j, ((fun x : Vector n k => x i j) '' S).Infinite := by
  by_contra! hf
  apply h
  refine (Set.Finite.pi (t := fun i => Set.univ.pi fun j =>
    (fun x : Vector n k => x i j) '' S) (fun i => Set.Finite.pi (hf i))).subset ?_
  exact fun x hx i _ j _ => ⟨x,hx,rfl⟩

omit [Field k] in
theorem sequence (h : S.Infinite) :
    ∃ x : ℕ → Vector n k, (∀ t, x t ∈ S) ∧ ∃ i j, Function.Injective (fun t => x t i j) := by
  obtain ⟨i,j,hi⟩ := varies h
  let a := hi.natEmbedding _
  choose x hx he using fun t => (a t).property
  refine ⟨x,hx,i,j,fun m l hm => a.injective (Subtype.ext ?_)⟩
  exact (he m).symm.trans (hm.trans (he l))

omit [Fintype ι] in
theorem representatives (s : ι → Extension k) : ∃ w : ι → ℕ → k, ∀ i, germ (w i) = s i := by
  have h (i) : ∃ x, germ x = s i := Filter.Germ.inductionOn (s i) fun x => ⟨x,rfl⟩
  choose w hw using h
  exact ⟨w,hw⟩

theorem limit [IsAlgClosed k] (h : S.Infinite) : ∃ y, Limit S y := by
  obtain ⟨x,hx,i,j,hij⟩ := sequence h
  obtain ⟨V,φ,hφ,hv⟩ := pole hij
  let b (i : ι) (j : Fin (n i)) := germ fun t => x t i j
  choose z hz hmul using fun i => scale V (b i)
  let v : Slots n → V := fun a => z a.1 a.2
  obtain ⟨y,h₁,h₀,hy⟩ := specialize V φ v
  refine ⟨y,⟨fun i => ?_,⟨i,h₀ _ (denominator V (hmul i j) hv)⟩,fun P hp => ?_⟩⟩
  · obtain ⟨a,ha⟩ := hz i
    exact ⟨a,h₁ ⟨i,a⟩ ha⟩
  obtain ⟨w,hw⟩ := representatives fun i => (z i none : Extension k)
  let u (t) := scaled (x t) (fun i => w i t)
  have he : V.subtype ∘ v = fun a => germ fun t => u t a := by
    funext a
    rcases a with ⟨k,_|l⟩
    · exact (hw k).symm
    change (z k (some l) : Extension _) = germ (w k * (fun t => x t k l))
    rw [map_mul,hw]
    exact hmul k l
  apply hy
  rw [hφ,he]
  exact evaluate u P fun t => hp _ (hx t) _

end BoxMoments.Poles
