/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ScaledInequality

namespace FlatnessBits.IntegerRows
open Binary BitRoutine FramePair ScaledInequality
open RowAccess (indexed)
variable {m n : ℕ}

def rhs (n : ℕ) :=
  (ColumnSigns.extract n ColumnSelection.dropAll true).tail.seq
    (RecordAt.routine.seq RoutedValues.field)

theorem right (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    (rhs n).Emits (indexed i.val (system A b)) (rational (b i)) := by
  have hs := RowAccess.select i (record ∘ b)
  rw [← List.map_ofFn,List.flatMap_map] at hs
  have he : fieldSolver.code = fieldCode := by
    dsimp only [fieldSolver,FramePair.pair,ProgramChain.compose,FrameTail.lift,
      FrameMachine.headSolver,unsigned,SignedOutput.solver,fieldCode]
  have hv : RoutedValues.field.Emits (record (b i)) (rational (b i)) :=
    from_solver he field_eval (field_spec _)
  exact chain (second _ (ColumnSigns.rhs_spec A b)) (chain hs hv)

def source (n : ℕ) : Fin (n+1) → BitRoutine := Fin.cons (rhs n) RowAccess.cell

def line (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) : Fin (n+1) → ℚ :=
  Fin.cons (b i) (A i)

theorem read (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) (j : Fin (n+1)) :
    (source n j).Emits (indexed i.val (system A b)) (rational (line A b i j)) := by
  cases j using Fin.cases with
  | zero => simpa only [source,line,Fin.cons_zero] using right A b i
  | succ k => simpa only [source,line,Fin.cons_succ] using RowAccess.cell_spec A b i k

abbrev Row (n : ℕ) := Fin (n+1) → ℤ

def table (v : Fin m → Row n) := (List.finRange m).flatMap (fun i => frame (fields (v i)))

def encode (n : ℕ) :=
  RowFamily.visit n ((ScaledInequality.write (source n)).seq (DescentPacket.wrap false))

theorem encoded (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (encode n).Emits (system A b) (table (fun i => entry (line A b i))) :=
  RowFamily.visited A b _ (fun i =>
    chain (written (source n) (line A b i) (read A b i)) (DescentPacket.framed _))

def Represents (s : Projection.System n) (v : Fin s.m → Row n) : Prop :=
  ∀ i, ∃ c : ℚ, 0 < c ∧ ∀ j, (v i j : ℚ) = c * line s.A s.b i j

theorem scaled (s : Projection.System n) :
    Represents s (fun i => entry (line s.A s.b i)) :=
  fun i => ⟨scale _,positive _,same _⟩

theorem start (s : Projection.System n) :
    ∃ v, Represents s v ∧ (encode n).Emits (system s.A s.b) (table v) :=
  ⟨_,scaled s,encoded s.A s.b⟩

end FlatnessBits.IntegerRows
