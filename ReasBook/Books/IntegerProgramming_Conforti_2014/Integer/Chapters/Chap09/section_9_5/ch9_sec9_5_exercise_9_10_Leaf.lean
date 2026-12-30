/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Stream

/-! Exercise 9.10. At a zero-variable leaf there can still be arbitrarily
many constraints. The machine checks the sign of every right-hand side up
to the first contradiction and writes the correct answer tag. -/
namespace FlatnessBits.Leaf
open Stream

def header : Program := (skipNat ⊙ₛ skipNat) 0 ++ [.pop true 9 9 9]

def code : Program :=
  header ++ (skipNat ⊙ₛ skipNat) 5 ++
    [.pop false 10 5 11,.emit false 12,.emit true 12,.halt]

noncomputable def solver : Solver := ⟨code, Polynomial.X + Polynomial.C 4⟩

theorem scan (l : List ℚ) :
    ∃ (tag : Bool) (cost : ℕ), (tag = false ↔ ∀ q ∈ l, 0 ≤ q) ∧
      execute code ((l.flatMap rational).length + 3) (state 9 (l.flatMap rational) []) =
        some ([tag],cost) := by
  induction l with
  | nil => exact ⟨false,3,by simp,rfl⟩
  | cons q qs ih =>
    by_cases hq : 0 ≤ q
    · obtain ⟨tag,cost,ht,he⟩ := ih
      have hs : decide (q.num < 0) = false := decide_eq_false (not_lt_of_ge (Rat.num_nonneg.mpr hq))
      let xs := natural q.num.natAbs ++ natural q.den
      have hx : rational q = false :: xs := by simp only [rational,integer,hs,xs,List.cons_append]
      have h := ((skip_nat q.num.natAbs).seq (skip_nat q.den)) header
        [.pop false 10 5 11,.emit false 12,.emit true 12,.halt]
        (qs.flatMap rational) [] [tag] ((qs.flatMap rational).length + 3) cost he
      change execute code ((qs.flatMap rational).length + 3 + xs.length)
        (state 5 (xs ++ qs.flatMap rational) []) = some ([tag],cost + xs.length) at h
      refine ⟨tag,cost + xs.length + 1,by simp [ht,hq],?_⟩
      rw [List.flatMap_cons,hx,List.cons_append,List.length_cons,List.length_append,
        show xs.length + (qs.flatMap rational).length + 1 + 3 =
          (qs.flatMap rational).length + 3 + xs.length + 1 by omega,execute]
      have hpc : code[9]? = some (.pop false 10 5 11) := rfl
      simp only [state,hpc,Option.bind_eq_bind,Option.bind_some,advance,Bool.false_eq_true,
        ↓reduceIte,List.tail_cons] at h ⊢
      rw [h]
      rfl
    · have hs : decide (q.num < 0) = true :=
        decide_eq_true (lt_of_not_ge (mt Rat.num_nonneg.mp hq))
      refine ⟨true,3,by simp [hq],?_⟩
      rw [List.flatMap_cons,show rational q = true :: (natural q.num.natAbs ++ natural q.den)
          by simp only [rational,integer,hs,List.cons_append],List.cons_append,Nat.add_comm]
      exact stable (fuel := 3) rfl _

variable {m : ℕ}

theorem run_leaf (A : Matrix (Fin m) (Fin 0) ℚ) (b : Fin m → ℚ) :
    ∃ tag : Bool, (tag = false ↔ ∀ i, 0 ≤ b i) ∧ solver.Produces (system A b) [tag] := by
  obtain ⟨tag,cost,ht,he⟩ := scan (List.ofFn b)
  refine ⟨tag, by simpa [List.mem_ofFn] using ht, ?_⟩
  have zero : (List.ofFn (fun i ↦ A i)).flatMap rationals = [] := by
    generalize List.ofFn _ = l
    induction l <;> simp_all [rationals]
  have start : execute code ((rationals b).length + 3 + 1) (state 4 (rationals b) []) =
      some ([tag],cost+1) := by
    rw [execute]
    have hpc : code[4]? = some (.pop true 9 9 9) := rfl
    change execute code ((rationals b).length + 3) (state 9 (rationals b) []) =
      some ([tag], cost) at he
    simp only [state,hpc,Option.bind_eq_bind,Option.bind_some,advance,↓reduceIte,List.tail_nil] at he ⊢
    rw [he]
    rfl
  have hh := ((skip_nat m).seq (skip_nat 0)) []
    ([Instr.pop true 9 9 9] ++ (skipNat ⊙ₛ skipNat) 5 ++
      [Instr.pop false 10 5 11,.emit false 12,.emit true 12,.halt]) (rationals b) [] [tag]
      ((rationals b).length + 3 + 1) (cost+1) start
  unfold Solver.Produces Produces
  simp only [solver,system,zero,List.append_nil,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  rw [List.length_append,show (natural m ++ natural 0).length + (rationals b).length + 4 =
    (rationals b).length + 3 + 1 + (natural m ++ natural 0).length by omega]
  exact ⟨_,hh⟩

theorem execution (A : Matrix (Fin m) (Fin 0) ℚ) (b : Fin m → ℚ) :
    ∃ (tag : Bool) (cost : ℕ), (tag = false ↔ ∀ i, 0 ≤ b i) ∧
      run code (system A b) ((system A b).length + 4) = some ([tag],cost) ∧
      1 < cost ∧ cost ≤ 5 * rational_linear_system_encoding_size A b + 6 := by
  obtain ⟨tag,ht,h⟩ := run_leaf A b
  obtain ⟨cost,he,hl,hu⟩ := Solver.measured h
  simp only [solver,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C] at he hu
  refine ⟨tag,cost,ht,he,hl,?_⟩
  have hs := (size_bounds A b).2
  rw [Nat.size_zero] at hs
  omega

theorem correct : FeasibilityCorrect solver 0 := by
  intro m A b
  obtain ⟨tag,ht,he⟩ := run_leaf A b
  have iff (x : Fin 0 → ℝ) : x ∈ rational_matrix_polyhedron A b ↔ ∀ i, 0 ≤ b i := by
    rw [mem_rational_matrix_polyhedron]
    simp [Pi.le_def]
  cases tag
  · exact .inl ⟨⟨0,(iff _).2 (ht.mp rfl)⟩,he⟩
  · refine .inr ⟨?_,he⟩
    intro h
    obtain ⟨z,hz⟩ := contains_integral_point_iff.mp h
    cases ht.mpr ((iff _).mp hz)

theorem search_zero : LenstraSearch 0 := ⟨solver,correct⟩

end FlatnessBits.Leaf
