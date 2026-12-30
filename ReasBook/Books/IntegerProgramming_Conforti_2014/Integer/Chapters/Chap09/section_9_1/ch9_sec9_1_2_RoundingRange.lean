/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DimensionRead

namespace FlatnessBits.RoundingRange
open Binary BitRoutine Polynomial TrialCover
attribute [local irreducible] FixedRounding.routine DimensionRead.choose

def machine : ℕ → ℕ → BitRoutine
  | 0, k => FixedRounding.routine 0 k
  | d+1, k => DimensionRead.choose (d+1) (FixedRounding.routine (d+1) k) (machine d k)

theorem covers_mono {n k l : ℕ} (h : Covers n k) (hl : k ≤ l) : Covers n l := by
  intro m A b hn
  obtain ⟨p,hp,he⟩ := h A b hn
  obtain ⟨j,hj,hg⟩ := List.mem_flatMap.mp hp
  exact ⟨p,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr
    (lt_of_lt_of_le (List.mem_range.mp hj) (Nat.succ_le_succ hl)),hg⟩,he⟩

theorem common (d : ℕ) : ∃ k, ∀ n ≤ d, Covers n k := by
  induction d with
  | zero =>
    obtain ⟨k,hk⟩ := covered 0
    exact ⟨k,by intro n hn; obtain rfl := Nat.eq_zero_of_le_zero hn; exact hk⟩
  | succ d ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := covered (d+1)
    refine ⟨max k l,?_⟩
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | ht
    · exact covers_mono hl (le_max_right _ _)
    · exact covers_mono (hk n (Nat.le_of_lt_succ ht)) (le_max_left _ _)

theorem dispatch {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {y : Bits} (he : (FixedRounding.routine n k).Emits (system A b) y)
    (d : ℕ) (hn : n ≤ d) : (machine d k).Emits (system A b) y := by
  induction d with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact he
  | succ d ih =>
    rw [machine]
    apply DimensionRead.chosen
    split
    · subst n
      exact he
    · exact ih (by omega)

/-- A single solver for all dimensions up to a prescribed cap. -/
theorem correct (d : ℕ) : ∃ s : Solver, ∀ n ≤ d, RoundingCorrect s n := by
  obtain ⟨k,hk⟩ := common d
  obtain ⟨p,hp⟩ := (machine d k).polynomial
  refine ⟨⟨(machine d k).code,p⟩,?_⟩
  intro n hn m A b hi hc
  obtain ⟨y,⟨C,a,hd,hin,hout,rfl,_⟩,he⟩ := FixedRounding.emitted A b (hk n hn) hi hc
  exact ⟨C,a,hd,hin,hout,to_solver p hp (dispatch A b he d hn)⟩

theorem measured (d : ℕ) : ∃ (k : ℕ) (p : Polynomial ℕ), ∀ {m n : ℕ}, n ≤ d →
    ∀ (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ y t, IndexedCode.compute (machine d k) (system A b) = some (y,t) ∧
      FrameRounding.Valid A b y ∧ y.length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨k,hk⟩ := common d
  obtain ⟨p,hp⟩ := (machine d k).polynomial
  refine ⟨k,p.comp (7*X+2),?_⟩
  intro m n hn A b hi hc
  obtain ⟨y,hv,he⟩ := FixedRounding.emitted A b (hk n hn) hi hc
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured (dispatch A b he d hn)
  refine ⟨y,t,ht,hv,hl,hb.trans ?_⟩
  rw [← hp,eval_comp]
  apply evalMono
  simpa using compact_size_bound A b hc

end FlatnessBits.RoundingRange
