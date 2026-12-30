/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Graph

open Mix722

section Exercise722

open ShortestPathLinearProgram

/-- A rational query point violates some admissible mixing inequality of type `(4.29)` when at
least one admissible index sequence yields a false instance of `mixingInequalityTypeOne`. -/
def HasViolatedMixingTypeOneInequality
    {n : ℕ} (b : Fin n → ℚ) (y : Fin (n + 1) → ℚ) : Prop :=
  ∃ s : List (Fin n),
    IsMixingIndexSequence b s ∧
      ¬ mixingInequalityTypeOne b s (fun i ↦ (y i : ℝ))

/-- A rational query point violates some admissible mixing inequality of type `(4.30)` when at
least one admissible index sequence yields a false instance of `mixingInequalityTypeTwo`. -/
def HasViolatedMixingTypeTwoInequality
    {n : ℕ} (b : Fin n → ℚ) (y : Fin (n + 1) → ℚ) : Prop :=
  ∃ s : List (Fin n),
    IsMixingIndexSequence b s ∧
      ¬ mixingInequalityTypeTwo b s (fun i ↦ (y i : ℝ))

/-- A type `(4.29)` mixing-separation instance admits a shortest-path reduction with linear bound
`C` when it can be encoded by a shortest-path instance on at most `C * n + C` vertices whose
negative `s,t` paths are exactly the violated mixing inequalities. -/
def HasMixingTypeOneShortestPathReduction
    {n : ℕ} (C : ℕ) (b : Fin n → ℚ) (y : Fin (n + 1) → ℚ) : Prop :=
  ∃ (vertexCount : ℕ) (A : Type) (P : ShortestPathLinearProgram (Fin vertexCount) A),
      vertexCount ≤ C * n + C ∧
        (HasViolatedMixingTypeOneInequality b y ↔ P.HasNegativeStPath)

/-- A type `(4.30)` mixing-separation instance admits a negative-cycle reduction with linear bound
`C` when it can be encoded by a shortest-path instance on at most `C * n + C` vertices whose
negative circuits are exactly the violated mixing inequalities. -/
def HasMixingTypeTwoNegativeCycleReduction
    {n : ℕ} (C : ℕ) (b : Fin n → ℚ) (y : Fin (n + 1) → ℚ) : Prop :=
  ∃ (vertexCount : ℕ) (A : Type) (P : ShortestPathLinearProgram (Fin vertexCount) A),
      vertexCount ≤ C * n + C ∧
        (HasViolatedMixingTypeTwoInequality b y ↔ P.HasNegativeLengthCircuit)

namespace Mix722
variable {n : ℕ} (b : Fin n → ℚ) (y : Fin (n+1) → ℚ) (wrap : Bool)

@[simp] theorem cast_f (i : Fin n) : (f b i : ℝ) = mixingFractionalPart b i := by
  unfold f mixingFractionalPart Int.fract
  rw [Rat.cast_sub, Rat.cast_intCast, Rat.floor_cast]

theorem sequence_iff (i : Fin n) (s : List (Fin n)) :
    IsMixingIndexSequence b (i::s) ↔ 0 < f b i ∧ ∃ j, Chain b i j s := by
  have aux : (i::s).IsChain (· < ·) ∧
      (i::s).IsChain (fun j k => mixingFractionalPart b j < mixingFractionalPart b k) ↔
      ∃ j, Chain b i j s := by
    induction s generalizing i with
    | nil => simp [Chain]
    | cons k s ih =>
      have hh : mixingFractionalPart b i < mixingFractionalPart b k ↔ f b i < f b k := by
        rw [← cast_f, ← cast_f, Rat.cast_lt]
      simp only [List.isChain_cons_cons, Chain, Step, hh, exists_and_left, ← ih]
      tauto
  rw [IsMixingIndexSequence,aux,←cast_f,Rat.cast_pos]

theorem cast_cost (i : Fin n) (s : List (Fin n)) :
    (cost b y i s : ℝ) =
      mixingInequalityTypeOneSumAux b (fun t => (y t : ℝ)) (mixingFractionalPart b i) s := by
  induction s generalizing i with
  | nil => simp [cost,mixingInequalityTypeOneSumAux]
  | cons k s ih => simp [cost,z,mixingInequalityTypeOneSumAux,ih]

def valid (s : List (Fin n)) : Prop :=
  if wrap then mixingInequalityTypeTwo b s (fun t => (y t : ℝ))
  else mixingInequalityTypeOne b s (fun t => (y t : ℝ))

theorem invalid_iff {i j : Fin n} {s : List (Fin n)} (h : Chain b i j s) :
    ¬ valid b y wrap (i::s) ↔ entry b y i + finish b y wrap i j s < 0 := by
  obtain ⟨t,ht⟩ := (chain_bounds b h).2.2
  rw [← Rat.cast_lt (K := ℝ)]
  cases wrap <;>
    simp only [valid, Bool.false_eq_true, if_false, if_true, mixingInequalityTypeOne,
      mixingInequalityTypeTwo, ht, not_le, entry, finish, z, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_zero, Rat.cast_one, Rat.cast_intCast, cast_f, cast_cost,
      mixingInequalityTypeOneSum, mixingInequalityTypeOneSumAux] <;>
    constructor <;> intro hlt <;> linarith only [hlt]

def decode (p : Pair b) := p.val.1 :: routes b y n p.val.1 p.val.2

theorem decode_negative (p : Pair b) (h : score b y wrap p < 0) :
    IsMixingIndexSequence b (decode b y p) ∧ ¬ valid b y wrap (decode b y p) := by
  have hc := routes_valid b y n p.property.2
  exact ⟨(sequence_iff b _ _).mpr ⟨p.property.1,_,hc⟩, (invalid_iff b y wrap hc).mpr h⟩

theorem separation_iff :
    (∃ s, IsMixingIndexSequence b s ∧ ¬ valid b y wrap s) ↔
      ∃ p : Pair b, score b y wrap p < 0 := by
  constructor
  · rintro ⟨_|⟨i,s⟩,hs,hv⟩
    · exact False.elim hs
    obtain ⟨hi,j,h⟩ := (sequence_iff b i s).mp hs
    obtain ⟨e,hl,_⟩ := chain_bounds b h
    have hm := routes_min b y n h (by omega)
    have hn := (invalid_iff b y wrap h).mp hv
    refine ⟨⟨(i,j),hi,e⟩, ?_⟩
    change entry b y i + finish b y wrap i j (routes b y n i j) < 0
    unfold finish at hn ⊢
    linarith only [hm,hn]
  · rintro ⟨p,hp⟩
    exact ⟨_, decode_negative b y wrap p hp⟩

theorem path_reduction :
    HasViolatedMixingTypeOneInequality b y ↔ (graph b y false).HasNegativeStPath :=
  (separation_iff b y false).trans (shortest_iff b y).symm

theorem cycle_reduction :
    HasViolatedMixingTypeTwoInequality b y ↔ (graph b y true).HasNegativeLengthCircuit :=
  (separation_iff b y true).trans (circuit_iff b y).symm

end Mix722

/-- Exercise 7.22. There is a uniform linear constant `C` such that, for every rational
mixing-set datum `b` and every rational query point `y`, the separation problem for the mixing
inequalities `(4.29)` reduces to deciding whether a shortest-path instance on a graph with at most
`C * n + C` nodes has a negative `s,t` path, and the separation problem for the mixing
inequalities `(4.30)` reduces to deciding whether a shortest-path instance on a graph with at most
`C * n + C` nodes contains a negative-cost directed cycle. -/
theorem exercise_7_22_mixing_inequalities_reduce_to_shortest_path_and_negative_cost_cycle
    (n : ℕ) :
    (∃ C : ℕ, 0 < C ∧
      ∀ b : Fin n → ℚ, ∀ y : Fin (n + 1) → ℚ,
        HasMixingTypeOneShortestPathReduction C b y) ∧
    (∃ C : ℕ, 0 < C ∧
      ∀ b : Fin n → ℚ, ∀ y : Fin (n + 1) → ℚ,
        HasMixingTypeTwoNegativeCycleReduction C b y) := by
  constructor
  · exact ⟨2, by decide, fun b y => ⟨n+2, Arc b, graph b y false, by omega, path_reduction b y⟩⟩
  · exact ⟨2, by decide, fun b y => ⟨n+2, Arc b, graph b y true, by omega, cycle_reduction b y⟩⟩

/-- First conclusion of Exercise 7.22: project the `(4.29)` shortest-path reduction from the
bundled statement. -/
theorem exercise_7_22_mixing_inequalities_4_29_reduce_to_shortest_path
    (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ b : Fin n → ℚ, ∀ y : Fin (n + 1) → ℚ,
        HasMixingTypeOneShortestPathReduction C b y := by
  exact (exercise_7_22_mixing_inequalities_reduce_to_shortest_path_and_negative_cost_cycle n).1

/-- Second conclusion of Exercise 7.22: project the `(4.30)` negative-cycle reduction from the
bundled statement. -/
theorem exercise_7_22_mixing_inequalities_4_30_reduce_to_negative_cost_cycle
    (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ b : Fin n → ℚ, ∀ y : Fin (n + 1) → ℚ,
        HasMixingTypeTwoNegativeCycleReduction C b y := by
  exact (exercise_7_22_mixing_inequalities_reduce_to_shortest_path_and_negative_cost_cycle n).2

end Exercise722
