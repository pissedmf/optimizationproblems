module

public import ModularHyperbolas.Counting

/-!
# Repeated reductions in a translated cube

The example in Section 1.2 has twelve distinct integer triples, all in one
residue class modulo two. A list enumeration computes them, and a general
injective map identifies that enumeration with the project's `fibre`.
-/

@[expose] public section

namespace ModularHyperbolas.Examples

/-- A triple of nonnegative integers viewed as an integer site. -/
def site (t : ℕ × ℕ × ℕ) : Fin 3 → ℤ :=
  ![t.1, t.2.1, t.2.2]

theorem site_injective : Function.Injective site := by
  rintro ⟨x, y, z⟩ ⟨a, b, c⟩ h
  have hx : (x : ℤ) = a := congrFun h 0
  have hy : (y : ℤ) = b := congrFun h 1
  have hz : (z : ℤ) = c := congrFun h 2
  simp [Int.ofNat_inj.mp hx, Int.ofNat_inj.mp hy, Int.ofNat_inj.mp hz]

/-- Enumerate the solutions in the cube with sides `(a, a + H]`. -/
def enumerate (a H q c : ℕ) : List (ℕ × ℕ × ℕ) :=
  let I := List.range' (a + 1) H
  let triples := I.flatMap fun x => I.flatMap fun y => I.map fun z => (x, y, z)
  triples.filter fun t => t.1 * t.2.1 * t.2.2 % q == c % q

private theorem mem_enumerate (a H q c x y z : ℕ) :
    (x, y, z) ∈ enumerate a H q c ↔
      (a < x ∧ x ≤ a + H) ∧ (a < y ∧ y ≤ a + H) ∧ (a < z ∧ z ≤ a + H) ∧
      x * y * z ≡ c [MOD q] := by
  simp [enumerate, List.mem_flatMap, Nat.ModEq, and_assoc, Nat.add_right_comm a 1 H]

private theorem mem_iff {q : ℕ} (a H c x y z : ℕ) (u : (ZMod q)ˣ)
    (hu : (u : ZMod q) = (c : ZMod q)) :
    site (x, y, z) ∈ fibre (fun _ => a) (fun _ => H) u ↔ (x, y, z) ∈ enumerate a H q c := by
  rw [mem_fibre, mem_enumerate, hu, ← ZMod.natCast_eq_natCast_iff]
  simp [box, Fin.forall_fin_succ, site, productMod, Fin.prod_univ_three, and_assoc]
  simp only [← Int.natCast_add, Int.ofNat_le, implies_true]

/-- On a nonnegative cube the list test agrees exactly with the translated
integer fibre, including cubes whose side length exceeds the modulus. -/
theorem fibre_eq_image {q : ℕ} (a H c : ℕ) (u : (ZMod q)ˣ)
    (hu : (u : ZMod q) = (c : ZMod q)) :
    fibre (fun _ : Fin 3 => a) (fun _ => H) u = (enumerate a H q c).toFinset.image site := by
  ext v
  rw [Finset.mem_image]
  constructor
  · intro hv
    have hb := (mem_fibre.mp hv).1
    have h0 (i : Fin 3) := Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans (hb i).1.le)
    have he : site ((v 0).toNat, (v 1).toNat, (v 2).toNat) = v := by
      funext i
      fin_cases i <;> simp [site, h0]
    refine ⟨_, List.mem_toFinset.mpr ((mem_iff a H c _ _ _ u hu).mp ?_), he⟩
    rwa [he]
  · rintro ⟨⟨x, y, z⟩, h, rfl⟩
    exact (mem_iff a H c _ _ _ u hu).mpr (List.mem_toFinset.mp h)

/-- The twelve ordered triples from the three unordered triples of Section 1.2. -/
def witnesses : List (ℕ × ℕ × ℕ) :=
  [(125, 127, 127), (125, 129, 129), (127, 125, 127), (127, 127, 125),
   (127, 129, 131), (127, 131, 129), (129, 125, 129), (129, 127, 131),
   (129, 129, 125), (129, 131, 127), (131, 127, 129), (131, 129, 127)]

theorem enumerate_512 : enumerate 123 8 512 381 = witnesses := by decide +kernel

/-- The inverse of `381` modulo `512` is `469`. -/
def target : (ZMod 512)ˣ := ⟨381, 469, by decide, by decide⟩

theorem fibre_512 :
    fibre (fun _ : Fin 3 => 123) (fun _ => 8) target = witnesses.toFinset.image site := by
  rw [← enumerate_512]
  exact fibre_eq_image 123 8 381 target (by decide)

theorem count_512 :
    (fibre (fun _ : Fin 3 => 123) (fun _ => 8) target).card = 12 := by
  rw [fibre_512, Finset.card_image_of_injective _ site_injective,
    List.toFinset_card_of_nodup (by decide : witnesses.Nodup)]
  rfl

/-- All twelve sites have the same reduction `(1,1,1)` modulo two. -/
theorem reduction_512 (v : Fin 3 → ℤ)
    (hv : v ∈ fibre (fun _ => 123) (fun _ => 8) target) :
    ∀ i, v i % 2 = 1 := by
  rw [fibre_512, Finset.mem_image] at hv
  obtain ⟨⟨x, y, z⟩, h, rfl⟩ := hv
  have odd : ∀ t ∈ witnesses, t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1 := by decide
  obtain ⟨hx, hy, hz⟩ := odd (x, y, z) (List.mem_toFinset.mp h)
  change x % 2 = 1 at hx
  change y % 2 = 1 at hy
  change z % 2 = 1 at hz
  intro i
  fin_cases i <;> simp [site] <;> omega

/-- In the cube `[1,4]³` there are eight representations of `1` modulo two,
despite there being only one possible triple of unit residues. -/
theorem wraparound :
    (fibre (fun _ : Fin 3 => 0) (fun _ => 4) (1 : (ZMod 2)ˣ)).card = 8 := by
  have h := fibre_eq_image 0 4 1 (1 : (ZMod 2)ˣ) (by decide)
  simp only [Nat.cast_zero] at h
  rw [h, Finset.card_image_of_injective _ site_injective]
  decide +kernel

end ModularHyperbolas.Examples
