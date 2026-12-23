module

public import BoxMoments.Rees.Laurent

/-!
# Reading the diagonal of a homogeneous equation

With z homogeneous of degree D, only degree (N−j)D in the jth
coefficient can contribute to degree ND. This is the passage from
ordinary integrality to integral dependence on powers of one ideal.
-/

@[expose] public section

noncomputable section

open Finset AddMonoidAlgebra

namespace BoxMoments.Rees

open Divisors

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {N : ℕ}

theorem cancel_tag {A : Type*} [CommRing A] {z t u : A} {a : ℕ → A}
    (h : Equation z t N a) (hu : t*u = 1) :
    (z*u)^N = ∑ j ∈ range N, a j * (z*u)^j := by
  unfold Equation at h
  rw [mul_pow,h,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have he : u^N = u^(N-j) * u^j := by rw [← pow_add,Nat.sub_add_cancel (mem_range.mp hj).le]
  rw [he,mul_pow,← mul_assoc, mul_assoc (a j * z^j) (t^(N-j)),← mul_pow,hu,one_pow,mul_one,mul_assoc]

theorem diagonal {a : ℕ → Laurent K} {z : K} {d : Index}
    (h : (single d z)^N = ∑ j ∈ range N, a j * (single d z)^j) :
    z^N = ∑ j ∈ range N, (a j).coeff ((N-j) • d) * z^j := by
  have he := congrArg (fun f => f.coeff (N • d)) h
  simp only [single_pow,coeff_single,Finsupp.single_eq_same,coeff_sum,sum_apply,
    coeff_mul_single_apply] at he
  exact he.trans (sum_congr rfl fun j hj => by rw [sub_nsmul _ (mem_range.mp hj).le])

namespace Filtration

variable {B : Filtration R}

theorem extract {a : ℕ → Laurent K} {z : R} {w : ℕ}
    (ha : ∀ i, B.Good (a i))
    (h : (single (weight w) (algebraMap R K z))^N =
      ∑ j ∈ range N, a j * (single (weight w) (algebraMap R K z))^j) :
    ∃ β : ℕ → K, (∀ j < N, B.Allowed ((N-j) • weight w) (β j)) ∧
      algebraMap R K z ^ N = ∑ j ∈ range N, β j * algebraMap R K z ^ j := by
  exact ⟨fun j => (a j).coeff ((N-j) • weight w),fun j _ => ha j _,diagonal h⟩

theorem clear_all {β : ℕ → K} {d : ℕ → Index} (s : Finset ℕ)
    (h : ∀ j ∈ s, B.Allowed (d j) (β j)) :
    ∃ n e : ℕ, 0 < n ∧ ∀ j ∈ s,
      ∃ x ∈ B.level (d j), algebraMap R K (B.den n e) * β j = algebraMap R K x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,Nat.one_pos,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨m,f,hm,z,hz,he⟩ := h j (mem_insert_self _ _)
    obtain ⟨n,e,hn,ha⟩ := ih fun _ hk => h _ (mem_insert_of_mem hk)
    refine ⟨n*m,e+f,Nat.mul_pos hn hm,?_⟩
    intro i hi
    rw [← den_mul,map_mul]
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨_,(B.level (d i)).mul_mem_left (B.den n e) hz,by rw [mul_assoc,he,map_mul]⟩
    obtain ⟨x,hx,hx'⟩ := ha i hi
    exact ⟨_,(B.level (d i)).mul_mem_left (B.den m f) hx,by rw [mul_comm _ (algebraMap _ _ _),
      mul_assoc,hx',map_mul]⟩

theorem clear_power {n e k : ℕ} {y : K} {i : Index} (hk : 0 < k)
    (h : ∃ x ∈ B.level i, algebraMap R K (B.den n e) * y = algebraMap R K x) :
    ∃ x ∈ B.level i, algebraMap R K (B.den n e)^k * y = algebraMap R K x := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact ⟨_,(B.level i).mul_mem_left ((B.den n e)^r) hx,by rw [pow_succ,mul_assoc,he,map_mul,map_pow]⟩

end Filtration

end BoxMoments.Rees
