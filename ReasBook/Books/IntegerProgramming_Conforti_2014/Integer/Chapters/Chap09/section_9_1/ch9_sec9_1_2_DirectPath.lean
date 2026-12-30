/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectHeader

namespace FlatnessBits.DirectPath
open ReadDigits LiftPath ReadSystem ResidualStorage

def signed : Bits → Option (Bits × Bits × ℕ)
  | [] => none
  | b::xs => Cursor.scan xs [b] 2

theorem signed_eq (xs : Bits) :
    signed xs = trace code (2*xs.length) ⟨0,xs,[],[]⟩ := by
  cases xs with
  | nil => rfl
  | cons b xs =>
    let inc (v : Option (Bits × Bits × ℕ)) := do
      let (a,x,c) ← v
      return (a,x,c+1)
    have e : trace code (2*xs.length+2) ⟨0,b::xs,[],[]⟩ =
        inc (inc (trace code (2*xs.length) ⟨3,xs,[],[b]⟩)) := by cases b <;> rfl
    rw [signed,List.length_cons,Nat.mul_succ,e,Cursor.exact_trace xs [b] 2 (2*xs.length) le_rfl]
    cases trace code (2*xs.length) ⟨3,xs,[],[b]⟩ with
    | none => rfl
    | some z =>
      obtain ⟨a,x,c⟩ := z
      simp [inc]
      omega

def frame (xs : Bits) : Option (Option Bits × Bits × ℕ) := do
  let (b :: ys,tail,t) ← signed xs | none
  return (if b then some ys else none,tail,t)

theorem frame_eq : frame = ResidualFrame.parse := by
  funext xs
  rw [frame,signed_eq]
  rfl

def int (xs : Bits) : Option (ℤ × Bits × ℕ) := do
  let (s :: ds,ys,t) ← signed xs | none
  let k := (ds.foldr Nat.bit 0 : ℕ)
  return ((if s then -(k : ℤ) else k),ys,t)

theorem int_eq : int = ReadDigits.int := by
  funext xs
  rw [int,signed_eq]
  rfl

def parse (k : ℕ) : (n : ℕ) → Parser (LiftPath.Path k n)
  | 0 => fun xs ↦ if h : k = 0 then some (h ▸ (Path.stop : LiftPath.Path k k),xs,0) else none
  | n+1 => fun xs ↦
    if h : k = n+1 then some (h ▸ (Path.stop : LiftPath.Path k k),xs,0)
    else do
      let (d,ys,t) ← many (many int n) (n+1) xs
      let (o,zs,u) ← many int (n+1) ys
      let (p,bs,v) ← parse k n zs
      return (.step (Matrix.of d) o p,bs,t+u+v)

theorem parse_eq : parse = ResidualPath.parse := by
  funext k n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parse,ResidualPath.parse,int_eq,ih]

def read (k : ℕ) (xs : Bits) (h : MarkerPrefix.Starts k xs) :
    Option (Residual k × Bits × ℕ) := do
  let (s,ys,t) := DirectHeader.decode k xs h
  let (p,zs,u) ← parse s.n k ys
  let (e,tail,v) ← frame zs
  return (⟨s,e,p⟩,tail,t+u+v)

theorem read_eq : read = MarkerPrefix.read := by
  funext k xs h
  rw [read,DirectHeader.decode_eq,parse_eq,frame_eq]
  rfl

theorem reads {k : ℕ} (r : Residual k) (tail : Bits) :
    ∃ t, (∀ h : MarkerPrefix.Starts k (record r ++ tail),
      read k (record r ++ tail) h = some (r,tail,t)) ∧ t ≤ 15*(record r).length := by
  rw [read_eq]
  exact MarkerPrefix.reads r tail

end FlatnessBits.DirectPath
