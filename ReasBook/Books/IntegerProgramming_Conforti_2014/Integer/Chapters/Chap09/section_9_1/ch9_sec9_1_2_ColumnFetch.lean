/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnRun

/-! Fetch instructions of the very same chained program on demand.
No fused instructions or discounted steps are used. -/
namespace FlatnessBits.ColumnFetch

structure View where
  len : ℕ
  get : ℕ → Option Instr

def exactView (p : Program) : View := ⟨p.length,fun i ↦ p[i]?⟩

@[noinline] def ofCode (p : Program) : View :=
  let v := p.toArray
  ⟨v.size,fun i ↦ v[i]?⟩

theorem array_eq (p : Program) : ofCode p = exactView p := by
  simp only [ofCode,exactView,List.size_toArray,List.getElem?_toArray]

open ProgramChain

@[noinline] def link (p q : View) : View :=
  let e := base p.len
  ⟨e + q.len,fun i ↦
    if i = 0 then some (.push true false (base 0))
    else if i < e then
      let j := (i-1)/13
      some (cell (base j) e ((p.get j).getD .halt) ((i-1)%13))
    else (q.get (i-e)).map (shift e)⟩

theorem link_eq (p q : Program) :
    link (exactView p) (exactView q) = exactView (chain p q) := by
  have hl : (chain p q).length = base p.length + q.length := by
    rw [chain,List.length_append,List.length_map,size]
  simp only [link,exactView,hl]
  congr 1
  funext i
  split
  · subst i
    rfl
  · split
    · have hj : (i-1)/13 < p.length := by unfold base at *; omega
      have he := fetch q (List.getElem?_eq_getElem hj) ((i-1)%13) (by omega)
      rw [show base ((i-1)/13)+(i-1)%13 = i by unfold base; omega] at he
      rw [he,List.getElem?_eq_getElem hj]
      rfl
    · rw [chain,List.getElem?_append_right (by rw [size]; omega),List.getElem?_map,size]

@[noinline] def head (p : View) : View :=
  ⟨FrameMachine.addr p.len, fun i ↦
    if i < 10 then (FrameMachine.header false)[i]?
    else if i < FrameMachine.addr p.len then
      let j := (i-10)/3
      some (FrameMachine.cell true (FrameMachine.addr j) ((p.get j).getD .halt) ((i-10)%3))
    else none⟩

theorem head_eq (p : Program) :
    head (exactView p) = exactView (FrameMachine.code false true p) := by
  simp only [head,exactView,FrameMachine.size]
  congr 1
  funext i
  split
  · rw [FrameMachine.code,List.getElem?_append_left (by
      rw [show (FrameMachine.header false).length = 10 from rfl]; assumption)]
  · split
    · have hj : (i-10)/3 < p.length := by unfold FrameMachine.addr at *; omega
      have he := FrameMachine.fetch false true (List.getElem?_eq_getElem hj) ((i-10)%3) (by omega)
      rw [show FrameMachine.addr ((i-10)/3)+(i-10)%3 = i by unfold FrameMachine.addr; omega] at he
      rw [he,List.getElem?_eq_getElem hj]
      rfl
    · exact (List.getElem?_eq_none (by rw [FrameMachine.size]; omega)).symm

def loop (p : View) : ℕ → Config → ℕ → Option (Bits × ℕ)
  | 0,_,_ => none
  | fuel+1,s,t =>
    match p.get s.pc with
    | none => none
    | some i =>
      match advance s i with
      | none => some (s.written.reverse,t+1)
      | some u => loop p fuel u (t+1)

theorem simulation (p : Program) (fuel : ℕ) (s : Config) (t : ℕ) :
    loop (exactView p) fuel s t = IndexedCode.loop p.toArray fuel s t := by
  induction fuel generalizing s t with
  | zero => rfl
  | succ fuel ih =>
    rw [loop,IndexedCode.loop,List.getElem?_toArray]
    simp only [exactView] at *
    cases h : p[s.pc]? with
    | none => rfl
    | some i =>
      cases e : advance s i with
      | none => simp [e]
      | some u => simp [e,ih]

end FlatnessBits.ColumnFetch

namespace FlatnessBits.ColumnFetch
open ColumnRun ColumnTape FractionTape

def stage (a b : BitRoutine) := ofCode (FractionStages.table a b)

theorem stage_eq (a b : BitRoutine) :
    stage a b = exactView (a.seq (RawAdd.batch (RawAdd.switch b))).code := by
  rw [stage,array_eq,FractionStages.table,SelectMatrix.preamble_eq,SignedColumn.same_code]
  rfl

def advanceView (n k : ℕ) :=
  link (ofCode BitRoutine.duplicate.code)
    (link (ofCode FieldOps.drop.tail.code)
      (link (ofCode (BitRoutine.head true removeFrame).code)
        (link (head (stage (loader (front n k)) BasisProducts.multiply))
          (head (stage (loader (back n)) RawAdd.add)))))

theorem advance_eq (n k : ℕ) :
    advanceView n k = exactView (advanceColumn n k).code := by
  simp only [advanceView,array_eq,stage_eq,head_eq,link_eq]
  rfl

def phases (d : ℕ) : ℕ → View
  | 0 => ofCode finish.code
  | i+1 => link (advanceView d i) (phases d i)

theorem phases_eq (d i : ℕ) : phases d i = exactView (ColumnRun.chain d i) := by
  induction i with
  | zero => exact array_eq _
  | succ i ih => rw [phases,advance_eq,ih,link_eq,ColumnRun.chain]

def programView (d : ℕ) :=
  link (ofCode (BasisProducts.compiled d))
    (link (ofCode (AttachWord.routine (seed d)).code) (phases d d))

theorem program_eq (d : ℕ) : programView d = exactView (program d) := by
  rw [programView,BasisProducts.same_code,array_eq,array_eq,phases_eq,link_eq,link_eq,program]

def executeView (d : ℕ) (xs : Bits) (f : ℕ) := loop (programView d) f {left := xs} 0

theorem agrees (d : ℕ) (xs : Bits) (f : ℕ) :
    executeView d xs f = run (program d) xs f := by
  rw [executeView,program_eq,simulation]
  exact IndexedCode.exact_run _ _ _

theorem eval_eq (d : ℕ) (xs : Bits) :
    executeView d xs (limit xs.length) = ColumnRun.eval d xs := by
  rw [agrees,ColumnRun.eval,IndexedCode.exact_run]

end FlatnessBits.ColumnFetch
