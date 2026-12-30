/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_6.ch7_sec7_6_theorem_7_27.Budget

/-! Construct iteration and radius counters in unary. Read one bit and write
one mark per input bit, concatenate for addition, and traverse the second
operand once per mark of the first for multiplication. Each operation has
one terminal mark. Instantiation at Form bounds exactly these same formulas. -/
namespace Weak727.Bits
open EllipsoidCut EllipsoidCut.Grid EncodingSize
variable {n : ℕ}

structure Counter (α : Type) where
  val : α
  work : α

section
variable {α : Type} [Add α] [Mul α] [∀ k, OfNat α k]

def measure (x : α) : Counter α := ⟨x,2*x+1⟩

instance (k : ℕ) : OfNat (Counter α) k :=
  ⟨⟨OfNat.ofNat k, OfNat.ofNat k + 1⟩⟩

instance : Add (Counter α) :=
  ⟨fun x y => ⟨x.val+y.val,x.work+y.work+x.val+y.val+1⟩⟩

instance : Mul (Counter α) :=
  ⟨fun x y => ⟨x.val*y.val,x.work+y.work+x.val*(2*y.val+1)+1⟩⟩

def primalSetup (m r v d : α) : Counter α × Counter α :=
  let N := measure m
  let B := measure r + 1
  let C := measure v
  let b := measure d + (2*(C+C)+3) + 2
  (B,4*(N+1)*(N+2)*(B+b)+1)

def dualSetup (m r v d : α) : Counter α :=
  let N := measure m
  let C := measure v
  let b := measure d + measure r + (2*(C+C)+3) + 4
  4*(N+1)*((N+1)+1)*(0+b)+1

end

def solveOpt (R : ℚ) (o : SepOracle n) (q : WeakOptimizationQuery n) : Answer n :=
  let u := primalSetup n (rational R) (rationalVector q.objective) (rational q.epsilon)
  let c := pad q.objective
  let r := evaluate (primalProbe o q) c u.1.val u.2.val
  let y := r.1.map Matrix.vecTail
  (y,u.1.work + u.2.work + (rationalVector c + r.2 + outputSize y))

def solveSep (R : ℚ) (o : OptOracle n) (q : WeakSeparationQuery n) : Answer n :=
  let u := dualSetup n (rational R) (rationalVector q.point) (rational q.delta)
  let s := evaluate (dualProbe o q) 0 0 u.val
  let w := rationalVector (0 : Vec (n+1)) + s.2 + 1
  match s.1 with
  | none => (none,u.work+w)
  | some z =>
    let r := normalize (Matrix.vecTail z)
    (some r.1,u.work+(w+r.2))

noncomputable def optTime (p : Polynomial ℕ) : Polynomial ℕ :=
  let u := primalSetup Budget.n Budget.R Budget.V Budget.D
  (u.1.work+u.2.work).poly + (Budget.primal p).poly

noncomputable def sepTime (p : Polynomial ℕ) : Polynomial ℕ :=
  let u := dualSetup Budget.n Budget.R Budget.V Budget.D
  u.work.poly + (Budget.dual p).poly

theorem solveOpt_spec {K : Set (V n)} {R : ℚ} (hK : circumscribed K R)
    {o : SepOracle n} (ho : ∀ q, validSep K q (o q)) {p : Polynomial ℕ}
    (hp : answerBound R WeakSeparationQuery.encodingSize o p) (q : WeakOptimizationQuery n) :
    validOpt K q (solveOpt R o q).1 ∧
    (solveOpt R o q).1 = (Weak727.optimize R o q).1 ∧
    outputSize (solveOpt R o q).1 ≤
      (1 + Budget.Qp).poly.eval (n+rational R+q.encodingSize) ∧
    (solveOpt R o q).2 ≤ (optTime p).eval (n+rational R+q.encodingSize) := by
  obtain ⟨hv,he,hs,hb⟩ := optimize_billed hK ho hp q
  let a : Budget.Sizes := ⟨n,rational R,rationalVector q.objective,rational q.epsilon⟩
  refine ⟨hv,he,hs.trans ((1+Budget.Qp).bound a),?_⟩
  let u := primalSetup Budget.n Budget.R Budget.V Budget.D
  simp only [optTime,Polynomial.eval_add]
  exact Nat.add_le_add ((u.1.work+u.2.work).bound a) (hb.trans (primal_polynomial p R q))

lemma solveSep_eq (R : ℚ) (o : OptOracle n) (q : WeakSeparationQuery n) :
    solveSep R o q = ((separateBilled R o q).1,
      (dualSetup n (rational R) (rationalVector q.point) (rational q.delta)).work +
        (separateBilled R o q).2) := by
  have he : (dualSetup n (rational R) (rationalVector q.point) (rational q.delta)).val =
      dualCalls R q := rfl
  simp only [solveSep,separateBilled,he]
  cases (evaluate (dualProbe o q) 0 0 (dualCalls R q)).1 <;> rfl

theorem solveSep_spec {R : ℚ} (hn : 0 < n)
    {o : OptOracle n} {p : Polynomial ℕ}
    (hp : answerBound R WeakOptimizationQuery.encodingSize o p) (q : WeakSeparationQuery n) :
    (solveSep R o q).1 = (separate R o q).1 ∧
    outputSize (solveSep R o q).1 ≤
      (1 + Budget.n * Budget.scale Budget.Qd).poly.eval (n+rational R+q.encodingSize) ∧
    (solveSep R o q).2 ≤ (sepTime p).eval (n+rational R+q.encodingSize) := by
  obtain ⟨he,hs,hb⟩ := separate_billed hn hp q
  rw [solveSep_eq]
  let a : Budget.Sizes := ⟨n,rational R,rationalVector q.point,rational q.delta⟩
  refine ⟨he,hs.trans ((1+Budget.n*Budget.scale Budget.Qd).bound a),?_⟩
  let u := dualSetup Budget.n Budget.R Budget.V Budget.D
  simp only [sepTime,Polynomial.eval_add]
  exact Nat.add_le_add (u.work.bound a) (hb.trans (dual_polynomial p R q))

end Weak727.Bits
