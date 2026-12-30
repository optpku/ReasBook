/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlagExchange
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnResume

/-! Materialize each strict comparison once, in order. The exchange
program consumes the resulting tape and emits the continuation bit.
Table construction, comparison arithmetic and joins are all charged.
Host traversal and reconstruction of typed numbers remain external. -/
namespace FlatnessBits.AllFlags
open Conforti96 RationalOrthogonal RationalAdjacent PrintedRun MatrixWrite Polynomial
open WordAdjacent (inspect inspect_spec inspectCost)
variable {n : ℕ} (B : RationalBasis n) (V : Change n)

def tape (A T : Table n) (endWord : Bits × ℕ) :
    List (Fin (n-1)) → Option (Bits × ℕ)
  | [] => some endWord
  | i::is => do
    let (b,t) ← inspect A T i
    let rest ← tape A T endWord is
    return WireWriter.join ([b],t) rest

def charge : List (Fin (n-1)) → ℕ
  | [] => (emit V).2
  | i::is => inspectCost (columns B V) (orth B V) i + charge is +
    (2*(1+(is.length+(enc V).length))+3)

theorem written (is : List (Fin (n-1))) :
    tape (columns B V) (orth B V) (emit V) is =
      some (is.map (bad B V) ++ enc V,charge B V is) := by
  induction is with
  | nil =>
    simp only [tape,charge,List.map_nil,List.nil_append]
    exact congrArg some (WriteLoop.emit_bound V le_rfl).1
  | cons i is ih =>
    simp only [tape,charge,inspect_spec,Option.bind_eq_bind,Option.bind_some,ih,
      Option.pure_def,WireWriter.join_eq,QueueFields.cat_spec,List.length_append,List.length_map,
      List.map_cons,List.cons_append,List.nil_append,List.length_cons,List.length_nil]

def prepare : Option (Bits × ℕ) := do
  let (A,t) ← ColumnResume.compute B V ColumnWire.trialLimit
  let (T,u) ← WordOrthogonalTable.run A n
  let (xs,r) ← tape A T (emit V) (List.finRange (n-1))
  return (xs,t+u+r)

def before := ColumnResume.cost B V ColumnWire.trialLimit + WordOrthogonalTable.cost (columns B V) n +
  charge B V (List.finRange (n-1))

theorem prepared : prepare B V = some (FlagExchange.source B V,before B V) := by
  simp only [prepare,ColumnResume.execution,WordOrthogonalTable.execution,
    Option.bind_eq_bind,Option.bind_some,← orth.eq_def,written]
  rfl

def run : Option (Bits × Bool × ℕ) := do
  let (xs,t) ← prepare B V
  let (b::ys,u) ← IndexedCode.compute (FlagExchange.machine n) xs | none
  return (ys,b,t+u)

def cost := before B V + FlagExchange.ticks B V

theorem stopped (h : pick B V = none) :
    run B V = some (enc V,false,cost B V) := by
  simp only [run,prepared,Option.bind_eq_bind,Option.bind_some,FlagExchange.execution,h,
    FlagExchange.output,Option.pure_def,cost]

theorem exchanged (i : Fin (n-1)) (h : pick B V = some i) :
    run B V = some (enc (interchange V i),true,cost B V) := by
  simp only [run,prepared,Option.bind_eq_bind,Option.bind_some,FlagExchange.execution,h,
    FlagExchange.output,Option.pure_def,cost]

theorem longer (h : pick B V = none) : (enc V).length < cost B V := by
  unfold cost FlagExchange.ticks
  rw [h,FlagExchange.work]
  omega

open WordTableLimit (size entry)

theorem tape_bound : ∃ q : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (U : Change d)
    (is : List (Fin (d-1))),
    charge A U is ≤ (emit U).2 + is.length *
      (q.eval (size (columns A U) + size (orth A U)) + (2*(1+(is.length+(enc U).length))+3)) := by
  obtain ⟨q,hq⟩ := WordAdjacentLimit.check_bound
  refine ⟨q,?_⟩
  intro d A U is
  induction is with
  | nil => simp [charge]
  | cons i is ih =>
    let s := size (columns A U) + size (orth A U)
    have hi : inspectCost (columns A U) (orth A U) i ≤ q.eval s :=
      hq _ _ _ s ((entry _ _).trans (Nat.le_add_right _ _))
        ((entry _ _).trans (Nat.le_add_left _ _))
        ((entry _ _).trans (Nat.le_add_left _ _))
    let f := fun m ↦ q.eval s + (2*(1+(m+(enc U).length))+3)
    have hm := Nat.mul_le_mul_left is.length (show f is.length ≤ f (is.length+1) by
      unfold f; omega)
    rw [charge,List.length_cons,Nat.succ_mul is.length]
    unfold f s at *
    omega

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (U : Change d),
    cost A U ≤ p.eval (A.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨w,hw⟩ := ColumnResume.cost_bound
  obtain ⟨p,hp⟩ := TableUniform.certified
  obtain ⟨q,hq⟩ := tape_bound
  let a := WordBasisColumns.envelope
  let b := p.comp a
  let z := (QueueBuild.limit SignedOutput.bound).comp (2*X)
  let f := q.comp (a+b) + (2*(1+(X+2*X))+3)
  refine ⟨w+b+(z+X*f)+(6*(X+2*X)+3),?_⟩
  intro d A U
  let s := A.encodingSize + RestoreSize.matrixSize U
  have ha : WordBasisColumns.cost A U + size (columns A U) ≤ a.eval s :=
    WordBasisColumns.bound A U
  have hb : WordOrthogonalTable.cost (columns A U) d + size (orth A U) ≤ b.eval s := by
    rw [show b = p.comp a from rfl,eval_comp]
    exact (hp _ d).trans (evalMono _ (show size (columns A U) ≤ a.eval s by omega))
  have hn : d ≤ s := (PrintedLength.dimension A).trans (Nat.le_add_right _ _)
  have hs : RestoreSize.matrixSize U ≤ s := Nat.le_add_left _ _
  have hl : (enc U).length ≤ 2*s := by rw [MatrixWrite.length]; omega
  have he : (emit U).2 ≤ z.eval s := by
    simp only [z,eval_comp,eval_mul,eval_ofNat,eval_X]
    exact (WriteLoop.emit_bound U hs).2
  have hc : charge A U (List.finRange (d-1)) ≤ z.eval s + s*f.eval s := by
    apply (hq _ _ _).trans
    rw [List.length_finRange]
    refine Nat.add_le_add he (Nat.mul_le_mul (by omega) ?_)
    simp only [f,eval_add,eval_comp,eval_mul,eval_X,eval_ofNat,eval_one]
    exact Nat.add_le_add (evalMono _ (by omega)) (by omega)
  have hc₀ := hw A U ColumnWire.trialLimit
  have ht := FlagExchange.bound A U
  rw [FlagExchange.length] at ht
  simp only [cost,before,eval_add,eval_mul,eval_X,eval_ofNat]
  unfold s at *
  omega

end FlatnessBits.AllFlags
