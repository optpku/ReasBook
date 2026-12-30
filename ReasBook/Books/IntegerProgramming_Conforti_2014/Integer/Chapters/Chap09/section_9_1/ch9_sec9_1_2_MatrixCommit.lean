/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MatrixPackets

/-! Decode the tagged fields and write the entire updated matrix.
The code depends only on dimension and column indices. -/
namespace FlatnessBits.MatrixCommit
open MatrixPackets Polynomial Binary RestoreSize
attribute [local irreducible] SignedRow.program
variable {n : ℕ} (U : Conforti96.Change n) (a : ℤ) (j k : Fin n)

def copyBits := BitRoutine.reverse.seq BitRoutine.reverse
theorem copy_spec (xs : Bits) : copyBits.Emits xs xs := by
  simpa only [List.reverse_reverse] using BitRoutine.chain (BitRoutine.rev xs) (BitRoutine.rev xs.reverse)

def reader := FieldBranch.branch copyBits SignedRow.program
def result := U * Matrix.transvection k j (-a)

theorem updated (c : Fin n × Fin n) :
    reader.Emits (datum U a j k c) (integer (result U a j k c.1 c.2)) := by
  rcases c with ⟨i,l⟩
  by_cases hl : l=j
  · subst l
    have he : result U a j k i j = U i j - a * U i k := by
      simp [result,sub_eq_add_neg,mul_comm]
    simp only [datum,he]
    exact FieldBranch.selected copyBits SignedRow.program true (SignedRow.emits _ _ _)
  · have he : result U a j k i l = U i l := by simp [result,hl]
    simp only [datum,if_neg hl,he]
    exact FieldBranch.selected copyBits SignedRow.program false (copy_spec _)

def write : BitRoutine where
  code := FrameMachine.code true false reader.code
  fuel := fun l ↦ l*(2*l+4*reader.fuel l+2)+2
  polynomial := by
    obtain ⟨p,hp⟩ := reader.polynomial
    exact ⟨X*(2*X+4*p+2)+2,fun l ↦ by simp only [eval_add,eval_mul,eval_X,eval_ofNat,hp]⟩

theorem written :
    write.Emits (packet U a j k) (MatrixWrite.enc (result U a j k)) := by
  obtain ⟨q,hq⟩ := reader.polynomial
  let p : Solver := ⟨reader.code,q⟩
  let out (c : Fin n × Fin n) := integer (result U a j k c.1 c.2)
  have h (c : Fin n × Fin n) : p.Produces (datum U a j k c) (out c) :=
    BitRoutine.to_solver q hq (updated U a j k c)
  have he := FrameMachine.list_spec false (datum U a j k) out (cells n) h
  rw [flatten]
  refine BitRoutine.from_solver (p := FrameMachine.listSolver false p) rfl ?_ he
  intro l
  simp only [FrameMachine.listSolver,p,write,eval_add,eval_mul,eval_X,eval_ofNat,hq]

def routine := (gather j k).seq write

theorem produces :
    (routine j k).Emits (input U a) (MatrixWrite.enc (result U a j k)) :=
  BitRoutine.chain (gathered U a j k) (written U a j k)

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (V : Conforti96.Change d)
    (b : ℤ) (s t : Fin d), ∃ steps,
    IndexedCode.compute (routine s t) (input V b) =
      some (MatrixWrite.enc (V * Matrix.transvection t s (-b)),steps) ∧
    (MatrixWrite.enc (V * Matrix.transvection t s (-b))).length < steps ∧
    steps ≤ p.eval (matrixSize V + EncodingSize.integer b) := by
  obtain ⟨q,hq⟩ := (routine (0 : Fin 1) 0).polynomial
  refine ⟨q.comp (2*X),?_⟩
  intro d V b s t
  obtain ⟨z,hz,hl,hb⟩ := BitRoutine.measured (produces V b s t)
  refine ⟨z,by rw [IndexedCode.compute,IndexedCode.exact_run]; exact hz,hl,?_⟩
  rw [eval_comp,eval_mul,eval_ofNat,eval_X,hq,← MatrixPackets.size]
  exact hb

theorem size_bound :
    (routine j k).code.length ≤ 1+13*(n*n*(27*(n*n)+75)+1) + (10+3*reader.code.length) := by
  change (ProgramChain.chain (gather j k).code (FrameMachine.code true false reader.code)).length ≤ _
  rw [ProgramChain.chain,List.length_append,List.length_map,ProgramChain.size,FrameMachine.size,
    ProgramChain.base,FrameMachine.addr]
  have := code_size j k
  omega

end FlatnessBits.MatrixCommit

namespace FlatnessBits.MatrixCommit
open MatrixPackets
variable {n : ℕ} (j k : Fin n)

/-- Construct the same frame instructions with indexed program lookups. -/
def code := ProgramChain.chain (gather j k).code (SignedColumn.indexedFrame reader.code)

def budget (l : ℕ) :=
  let s := 1+l*(18*l+6)
  s*(2*s+4*reader.fuel s+2)+2 + ProgramChain.allowance l s+1

theorem exact_code : code j k = (routine j k).code := by
  rw [code,SignedColumn.same_code]
  rfl

theorem exact_budget (l : ℕ) : budget l = (routine j k).fuel l := rfl

def applyStep (xs : Bits) := IndexedCode.evalCode (code j k) xs (budget xs.length)

theorem exact_step (xs : Bits) :
    applyStep j k xs = IndexedCode.compute (routine j k) xs := by
  rw [applyStep,exact_code,exact_budget j k]
  rfl

end FlatnessBits.MatrixCommit
