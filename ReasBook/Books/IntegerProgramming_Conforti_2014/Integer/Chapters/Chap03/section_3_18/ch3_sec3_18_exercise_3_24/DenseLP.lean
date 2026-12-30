/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.Machine
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveForward
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Feasibility

/-! A single family of *all* dense rational constraint systems.  Its index
does not contain an objective, a proposed upper bound or a witness. -/
namespace LPCalls.Dense
open ChapterOneCheck EncodingSize EllipsoidCut EllipsoidCut.Grid Polynomial
open EllipsoidCut.Grid.Objective
open scoped Matrix

abbrev Data := Σ n, System n

def width (i : Data) := i.1 + length i.2.A i.2.b

def constraints (i : Data) := region i.2

lemma described : IsWellDescribedFamily width Sigma.fst constraints := by
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨X, fun i => ?_⟩
  obtain ⟨ha,hb,_⟩ := entries i.2.A i.2.b
  rw [eval_X]
  exact ⟨Nat.le_add_right ..,i.2.m,i.2.A,i.2.b,rfl,
    fun j k => (ha j k).trans (Nat.le_add_left ..),
    fun j => (hb j).trans (Nat.le_add_left ..)⟩

/-- Close over the compiled tests once, then run the selected branch once
per query to obtain both the answer and the bill. -/
def readPlan {n : ℕ} (t : FixedQuery.Plan n) : Opaque.Source n where
  ask x :=
    let z := t.run x
    (z.1.1,z.2)
  writes _ _ _ h := Opaque.answer_length _ _ h

def scanner (i : Data) : Opaque.Source i.1 :=
  readPlan (table i.2.A i.2.b)

lemma separates (i : Data) (x : Vec i.1) :
    FixedQuery.Separates (constraints i) x ((scanner i).ask x).1 :=
  table_correct i.2.A i.2.b x

noncomputable def scanBound : Polynomial ℕ :=
  let s := X + X*X + X
  X * (100*(s+3)^4 + 100*(s+(2*s+3)+3)^4 + 1 + (1+s)) + 1

lemma scan_cost (i : Data) (x : Vec i.1) :
    ((scanner i).ask x).2 ≤ scanBound.eval (width i + rationalVector x) := by
  refine (table_le i.2.A i.2.b (x:=x) le_rfl).trans ?_
  simp only [scanBound,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,
    tableCost,FixedQuery.rowOverhead,QueryBits.bound,width]
  gcongr <;> omega

/-- The variable count comes from the dense objective, even for a system
with zero rows. The right hand side pays for every row even when n = 0. -/
def data (q : Query) : Data := ⟨q.n,q.sys⟩

lemma input_size (q : Query) :
    width (data q) + rationalVector q.c ≤ 2*q.bits ∧ q.sys.m ≤ q.bits := by
  have hn := dimension q.c
  have hm := dimension q.sys.b
  change q.n + (rationalMatrix q.sys.A + rationalVector q.sys.b) +
    rationalVector q.c ≤ 2*q.bits ∧ _
  unfold Query.bits System.bitsOf
  omega

def full (a b : Phase) (q : Query) : Axis.Result q.n × ℕ :=
  optimize a b (width (data q)) (scanner (data q)) q.c

theorem uniform : ∃ a b : Phase, ∃ p : Polynomial ℕ, ∀ q : Query,
    Axis.Correct (region q.sys) q.c (full a b q).1 ∧
    (full a b q).2 ≤ p.eval (2*q.bits) := by
  obtain ⟨a,b,p,h⟩ := forward described scanner separates scanBound scan_cost
  refine ⟨a,b,p,fun q => ?_⟩
  obtain ⟨hc,ht⟩ := h (data q) q.c
  exact ⟨hc,ht.trans (LP.poly_mono p (input_size q).1)⟩

end LPCalls.Dense
