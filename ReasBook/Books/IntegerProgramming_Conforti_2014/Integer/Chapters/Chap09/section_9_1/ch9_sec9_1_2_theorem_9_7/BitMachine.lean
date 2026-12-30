/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Polynomial.Eval.Defs
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_9.Encoding

/-! A finite program on two bit stacks. Input starts on the left stack. Each
instruction costs one step, including halt. Only emit can write an output bit.
An invalid instruction pointer or exhausted fuel cannot certify a result. -/

namespace FlatnessBits

abbrev Bits := List Bool

inductive Instr where
  | push (right bit : Bool) (next : Nat)
  | pop (right : Bool) (empty onZero onOne : Nat)
  | emit (bit : Bool) (next : Nat)
  | halt

abbrev Program := List Instr

structure Config where
  pc : Nat := 0
  left : Bits
  right : Bits := []
  written : Bits := []

def advance (s : Config) : Instr → Option Config
  | .halt => none
  | .emit bit k => some { s with pc := k, written := bit :: s.written }
  | .push true bit k => some { s with pc := k, right := bit :: s.right }
  | .push false bit k => some { s with pc := k, left := bit :: s.left }
  | .pop r e z o =>
    let stack := if r then s.right else s.left
    let k := match stack with
      | [] => e
      | false :: _ => z
      | true :: _ => o
    if r then some { s with pc := k, right := stack.tail }
    else some { s with pc := k, left := stack.tail }

/-- The counter records instructions actually executed, independently of unused fuel. -/
def execute (p : Program) : Nat → Config → Option (Bits × Nat)
  | 0, _ => none
  | fuel + 1, s => do
    let i ← p[s.pc]?
    match advance s i with
    | none => some (s.written.reverse, 1)
    | some t =>
      let result ← execute p fuel t
      return (result.1, result.2 + 1)

def run (p : Program) (input : Bits) (fuel : Nat) :=
  execute p fuel { left := input }

theorem cost_bounds {p : Program} {fuel cost : Nat} {s : Config} {out : Bits}
    (h : execute p fuel s = some (out, cost)) :
    0 < cost ∧ cost ≤ fuel ∧ out.length < s.written.length + cost := by
  induction fuel generalizing s cost with
  | zero => simp [execute] at h
  | succ fuel ih =>
    cases hi : p[s.pc]? with
    | none => simp [execute, hi] at h
    | some i =>
      cases ha : advance s i with
      | none =>
        simp [execute, hi, ha] at h
        rcases h with ⟨rfl, rfl⟩
        simp
      | some t =>
        cases he : execute p fuel t with
        | none => simp [execute, hi, ha, he] at h
        | some pair =>
          rcases pair with ⟨bits, k⟩
          simp [execute, hi, ha, he] at h
          rcases h with ⟨rfl, rfl⟩
          have hw : t.written.length ≤ s.written.length + 1 := by
            cases i with
            | halt => simp [advance] at ha
            | emit => simp [advance] at ha; subst t; simp
            | push r => cases r <;> simp [advance] at ha <;> subst t <;> simp
            | pop r => cases r <;> simp [advance] at ha <;> subst t <;> simp
          have := ih he
          omega

/-- Extra fuel cannot change the answer or the measured cost. -/
theorem stable {p : Program} {fuel : Nat} {s : Config} {result : Bits × Nat}
    (h : execute p fuel s = some result) (extra : Nat) :
    execute p (fuel + extra) s = some result := by
  induction fuel generalizing s result with
  | zero => simp [execute] at h
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases hi : p[s.pc]? with
    | none => simp [execute, hi] at h
    | some i =>
      cases ha : advance s i with
      | none => simpa [execute, hi, ha] using h
      | some t =>
        cases he : execute p fuel t with
        | none => simp [execute, hi, ha, he] at h
        | some pair => simpa [execute, hi, ha, he, ih he] using h

/-- Success requires the actual output of the program within the specified budget. -/
def Produces (p : Program) (input output : Bits) (budget : Nat) : Prop :=
  ∃ cost, run p input budget = some (output, cost)

theorem Produces.output_lt {p : Program} {input output : Bits} {budget : Nat}
    (h : Produces p input output budget) : output.length < budget := by
  obtain ⟨cost, hc⟩ := h
  unfold run at hc
  have hb := cost_bounds hc
  simp only [Nat.zero_add, List.length_nil] at hb
  omega

theorem run_unique {p : Program} {input : Bits} {f g : Nat} {a b : Bits × Nat}
    (ha : run p input f = some a) (hb : run p input g = some b) : a = b := by
  unfold run at ha hb
  have hf := stable ha g
  have hg := stable hb f
  rw [Nat.add_comm] at hf
  exact Option.some.inj (hf.symm.trans hg)

theorem no_zero_cost (p : Program) (input output : Bits) (fuel : Nat) :
    run p input fuel ≠ some (output, 0) := by
  intro h
  unfold run at h
  exact (Nat.lt_irrefl 0) (cost_bounds h).1

theorem Produces.unique {p : Program} {x a b : Bits} {f g : Nat}
    (ha : Produces p x a f) (hb : Produces p x b g) : a = b := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact congrArg Prod.fst (run_unique ha hb)

/-- Prefix-free natural numbers. Each binary digit b is transmitted as 1b,
and 0 marks the end. The sign bit precedes an integer's magnitude. -/
def natural (x : Nat) : Bits := x.bits.flatMap (fun b => [true, b]) ++ [false]

def readNat : Bits → Option (Nat × Bits)
  | false :: tail => some (0, tail)
  | true :: b :: rest => do
    let (n, tail) ← readNat rest
    return (Nat.bit b n, tail)
  | _ => none

@[simp] theorem readNat_natural (n : Nat) (xs : Bits) :
    readNat (natural n ++ xs) = some (n, xs) := by
  induction n using Nat.binaryRec' with
  | zero => simp [natural, readNat]
  | bit b n h ih =>
    have he : natural (Nat.bit b n) = true :: b :: natural n := by
      simp [natural, Nat.bits_append_bit n b h]
    rw [he]
    simp [readNat, ih]

theorem natural_length (n : Nat) : (natural n).length = 2 * n.size + 1 := by
  rw [← Nat.size_eq_bits_len]
  unfold natural
  induction n.bits with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    omega

def integer (x : Int) : Bits := decide (x < 0) :: natural x.natAbs

def readInt : Bits → Option (Int × Bits)
  | [] => none
  | neg :: xs => do
    let (n, tail) ← readNat xs
    return (if neg then -(n : Int) else n, tail)

@[simp] theorem readInt_integer (i : Int) (xs : Bits) :
    readInt (integer i ++ xs) = some (i, xs) := by
  simp [integer, readInt]
  split
  · rename_i h; rw [abs_of_neg h]; simp
  · rename_i h; rw [abs_of_nonneg (le_of_not_gt h)]

def vector {n : Nat} (v : Fin n → Int) : Bits :=
  (List.ofFn v).flatMap integer

theorem vector_injective {n : Nat} : Function.Injective (@vector n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro v w h
    simp only [vector, List.ofFn_succ, List.flatMap_cons] at h
    have e := congrArg readInt h
    rw [readInt_integer, readInt_integer] at e
    have eq := Prod.mk.inj (Option.some.inj e)
    have ht : (fun i : Fin n => v i.succ) = (fun i : Fin n => w i.succ) := ih eq.2
    funext i
    exact Fin.cases eq.1 (fun j => congrFun ht j) i

def rational (q : ℚ) : Bits := integer q.num ++ natural q.den

theorem rational_length (q : ℚ) :
    (rational q).length = 2 * EncodingSize.rational q + 1 := by
  simp only [rational, integer, List.length_append, List.length_cons,
    natural_length, EncodingSize.rational_eq]
  omega

def rationals {n : Nat} (v : Fin n → ℚ) : Bits :=
  (List.ofFn v).flatMap rational

def system {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Bits :=
  natural m ++ natural n ++ (List.ofFn (fun i => A i)).flatMap rationals ++ rationals b

/-- A fixed piece of finite code. The polynomial is a deadline; the cost is
computed by execution. All input and output encodings are fixed by the problem. -/
structure Solver where
  code : Program
  bound : Polynomial Nat

def Solver.Produces (s : Solver) (input output : Bits) : Prop :=
  FlatnessBits.Produces s.code input output (s.bound.eval input.length)

theorem Solver.measured {s : Solver} {input output : Bits} (h : s.Produces input output) :
    ∃ cost, run s.code input (s.bound.eval input.length) = some (output, cost) ∧
      output.length < cost ∧ cost ≤ s.bound.eval input.length := by
  obtain ⟨cost, hc⟩ := h
  refine ⟨cost, hc, ?_⟩
  unfold run at hc
  have hb := cost_bounds hc
  simpa using And.intro hb.2.2 hb.2.1

end FlatnessBits
