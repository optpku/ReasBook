/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetSearch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GridSize

/-! Total metered arithmetic along the first-stage search. The bound
retains the number of candidates and the stopping level explicitly.
It is not a polynomial bound in the input length alone. -/
namespace FlatnessBits.DetSearchCost
open FlatnessGeometry RationalGrid
open Columns (Shape)
variable {m n : ℕ}

def capacity (n k : ℕ) := n * (n * (2*k.size + 1)) + n * (2*k.size + 1)

theorem scalar_bound {q : ℚ} {j k : ℕ} (h : q ∈ scalars j) (hj : j ≤ k) :
    EncodingSize.rational q ≤ 2*k.size + 1 := by
  have hq := (GridSize.scalar_height h).trans (Nat.size_le_size hj)
  unfold ReducedSize.height at hq
  rw [EncodingSize.rational_eq]
  omega

theorem vector_bound {v : Fin n → ℚ} {j k : ℕ}
    (h : v ∈ vectors (scalars j) n) (hj : j ≤ k) :
    EncodingSize.rationalVector v ≤ n * (2*k.size+1) := by
  have he := (vectors_mem _ _).mp h
  simpa [EncodingSize.rationalVector] using Finset.sum_le_sum
    (s := Finset.univ) (fun i _ ↦ scalar_bound (he i) hj)

theorem capacity_bound {j k : ℕ} {q : Data n} (h : q ∈ grid n j) (hj : j ≤ k) :
    rational_linear_system_encoding_size q.1 q.2 ≤ capacity n k := by
  obtain ⟨⟨C,a⟩,hm,rfl⟩ := List.mem_map.mp h
  obtain ⟨hc,ha⟩ := List.mem_product.mp hm
  have hf := (vectors_mem _ _).mp hc
  unfold capacity rational_linear_system_encoding_size
  refine Nat.add_le_add ?_ (vector_bound ha hj)
  simpa [rational_matrix_encoding_size] using Finset.sum_le_sum
    (s := Finset.univ) (fun i _ ↦ vector_bound (hf i) hj)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem first_system :
    DetSearch.first (system A b) =
      (DetSearch.run A b).map fun z ↦
        ((system (innerMatrix z.1.1.1) z.1.1.2,z.1.2),z.2) := by
  have e : SystemReader.decode (system A b) = some ⟨m,n,A,b⟩ :=
    SystemReader.decode_encode ⟨m,n,A,b⟩
  cases h : DetSearch.run A b <;> simp [DetSearch.first,e,h]

theorem domain : (DetSearch.first (system A b)).isSome = true ↔
    (interior (rational_matrix_polyhedron A b)).Nonempty ∧
    IsCompact (rational_matrix_polyhedron A b) := by
  rw [← RoundingBits.first_domain, ← DetSearch.first_eq, Option.isSome_map]

theorem trace {y : Bits} {c t : ℕ}
    (h : DetSearch.first (system A b) = some ((y, c), t)) :
    ∃ (C : Shape n) (a : Fin n → ℚ), IsUnit C.det ∧
      E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C a ∧
      y = system (innerMatrix C) a ∧ RoundingBits.first (system A b) = some (y,c) := by
  have he : RoundingBits.first (system A b) = some (y,c) := by
    rw [← DetSearch.first_eq,h]; rfl
  obtain ⟨C,a,_,hc,hi,ho,e,_⟩ := RoundingBits.first_spec A b he
  exact ⟨C,a,hc,hi,ho,e,he⟩

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)),
    let k := RoundingSearch.level A b hi hk
    ∃ y c t, DetSearch.first (system A b) = some ((y, c), t) ∧
      t ≤ c * p.eval (n + (system A b).length + capacity n k) ∧
      y.length ≤ GridSize.limit n k ∧
      (∑ j ∈ Finset.range k, ((2 * j + 1) * j) ^ (n * n + n)) < c ∧
      c ≤ ∑ j ∈ Finset.range (k+1), ((2 * j + 1) * j) ^ (n * n + n) := by
  obtain ⟨p,hp⟩ := DetPolynomial.polynomial n
  refine ⟨p,?_⟩
  intro m A b hi hk
  let k := RoundingSearch.level A b hi hk
  let u := p.eval (n + (system A b).length + capacity n k)
  have hu (j : ℕ) (hj : j ≤ k) (q : Data n) (hq : q ∈ grid n j) :
      (DetSearch.inspect A b q).2 ≤ u := by
    rw [DetSearch.inspect_spec]
    apply (hp A b q.1 q.2).trans
    apply evalMono
    exact Nat.add_le_add (Nat.add_le_add_left (size_bounds A b).1 _) (capacity_bound hq hj)
  have ht := DetSearch.loop_bound A b hi hk 0 (Nat.zero_le _) u hu
  have he := DetSearch.loop_spec A b hi hk 0 (Nat.zero_le _)
  have hr := RoundingLoop.loop_spec A b hi hk 0 (Nat.zero_le _)
  have hd := (DomainTest.check_iff A b).mpr ⟨hi,hk⟩
  rw [first_system,DetSearch.run,dif_pos hd]
  let z := DetSearch.loop A b hi hk 0 (Nat.zero_le _)
  have hm : z.1.1 ∈ grid n k := by
    have e : z.1.1 = RoundingSearch.generate A b hi hk :=
      (congrArg Prod.fst he).trans hr.1
    rw [e]
    exact List.mem_of_find?_eq_some (RoundingSearch.first A b hi hk).1
  refine ⟨system (innerMatrix z.1.1.1) z.1.1.2,z.1.2,z.2,rfl,ht,
    GridSize.output_bound hm,?_⟩
  have ec : z.1.2 = _ := (congrArg Prod.snd he).trans hr.2
  have ha := RoundingLoop.scan_spec A b (grid n k)
  have ht' := ha.2.2.2 (by rw [ha.1.trans (RoundingSearch.first A b hi hk).1]; simp)
  constructor
  · rw [ec, Finset.range_eq_Ico]
    exact Nat.lt_add_of_pos_right ht'
  · rw [ec, Finset.sum_range_succ, Finset.range_eq_Ico]
    exact Nat.add_le_add_left (ha.2.1.trans_eq (grid_length n k)) _

/-- Every completed positive level inspected at least one candidate. -/
theorem level_le_count (n k c : ℕ)
    (h : (∑ j ∈ Finset.range k, ((2 * j + 1) * j) ^ (n * n + n)) < c) : k ≤ c := by
  have aux (l : ℕ) :
      l ≤ (∑ j ∈ Finset.range (l+1), ((2 * j + 1) * j) ^ (n * n + n)) := by
    induction l with
    | zero => exact Nat.zero_le _
    | succ l ih =>
      rw [Finset.sum_range_succ]
      have hp : 0 < ((2*(l+1)+1)*(l+1))^(n*n+n) := by positivity
      exact Nat.add_le_add ih hp
  cases k with
  | zero => exact Nat.zero_le _
  | succ l => exact Nat.succ_le_of_lt ((aux l).trans_lt h)

/-- A bound in the input word length and the *observed* candidate count.
No stopping-level parameter is required. This still depends on the
number of candidates, for which no polynomial upper bound is asserted. -/
theorem receipt_bound (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (y : Bits) (c t : ℕ),
    DetSearch.first (system A b) = some ((y, c), t) →
      t ≤ c * p.eval ((system A b).length + c.size) := by
  obtain ⟨p,hp⟩ := measured n
  let X := Polynomial.X (R := ℕ)
  let N := Polynomial.C (R := ℕ) n
  refine ⟨p.comp (N + X + (N * (N * (2*X+1)) + N * (2*X+1))),?_⟩
  intro m A b y c t hr
  obtain ⟨hi,hk⟩ := (domain A b).mp (by rw [hr]; rfl)
  obtain ⟨z,d,u,he,ht,_,hl,_⟩ := hp A b hi hk
  rw [hr] at he
  obtain ⟨h₁,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
  have hsize := Nat.size_le_size (level_le_count _ _ _ hl)
  apply ht.trans
  apply Nat.mul_le_mul_left
  rw [Polynomial.eval_comp]
  apply evalMono
  simp only [N,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_C,Polynomial.eval_X,capacity]
  have hs := hsize.trans (Nat.le_add_left _ (system A b).length)
  gcongr
  omega

end FlatnessBits.DetSearchCost
