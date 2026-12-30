/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChainSteps

/-! Each successful execution of the first program leaves the second
program its exact input on an otherwise empty machine. The time bound
depends only on original input length and executed instructions. -/
namespace FlatnessBits.ProgramChain

def space (s : Config) := s.left.length + s.right.length + s.written.length

def ticks (s : Config) : Instr → ℕ
  | .push r _ _ | .pop r _ _ _ => if r then 2 else 1
  | .emit _ _ => 8*s.right.length+5
  | .halt => s.left.length+2*s.right.length+2*s.written.length+3

theorem progress {s t : Config} {i : Instr} (h : advance s i = some t) :
    space t ≤ space s + 1 := by
  rcases s with ⟨j,l,r,w⟩
  cases i with
  | halt => contradiction
  | emit => cases h; simp [space]; omega
  | push side => cases side <;> cases h <;> simp [space] <;> omega
  | pop side => cases side <;> cases h <;> simp [space] <;> omega

theorem ticks_bound (s : Config) (i : Instr) : ticks s i ≤ 8*space s+5 := by
  cases i <;> simp only [ticks,space] <;> (try split_ifs) <;> omega

variable {p : Program} (q : Program)

theorem instruction {s t : Config} {i : Instr}
    (hi : p[s.pc]? = some i) (ha : advance s i = some t) :
    Steps (chain p q) (encode s) (encode t) (ticks s i) := by
  rcases s with ⟨j,l,r,w⟩
  change p[j]? = some i at hi
  have f := fetch q hi
  cases i with
  | halt => contradiction
  | emit b k =>
    cases ha
    exact emit q hi l r w
  | push side b k =>
    cases side
    · cases ha
      exact step (f 0 (by decide)) rfl stop
    · cases ha
      refine step (f 0 (by decide)) rfl ?_
      exact step (f 1 (by decide)) rfl stop
  | pop side e z o =>
    cases side
    · cases l with
      | nil => cases ha; exact step (f 0 (by decide)) rfl stop
      | cons a l => cases a <;> cases ha <;> exact step (f 0 (by decide)) rfl stop
    · cases r with
      | nil =>
        cases ha
        refine step (f 0 (by decide)) rfl ?_
        exact step (f 1 (by decide)) rfl stop
      | cons a r =>
        cases a <;> cases ha <;> refine step (f 0 (by decide)) rfl ?_ <;>
          exact step (f 2 (by decide)) rfl stop

def allowance (l n : ℕ) := n * (8*(l+n)+5)

theorem simulate {f c : ℕ} {s : Config} {y : Bits}
    (h : execute p f s = some (y, c)) :
    ∃ t, Steps (chain p q) (encode s) (state (base p.length) y []) t ∧
      t ≤ allowance (space s) c := by
  induction f generalizing s c with
  | zero => contradiction
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [execute,hi] at h
    | some i =>
      cases ha : advance s i with
      | none =>
        simp only [execute,hi,Option.bind_eq_bind,Option.bind_some,ha,Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        cases i with
        | halt =>
          refine ⟨_,finish q hi s.left s.right s.written,?_⟩
          simp only [allowance,one_mul,space]
          omega
        | push side => cases side <;> contradiction
        | pop side => cases side <;> contradiction
        | emit => contradiction
      | some u =>
        cases hu : execute p f u with
        | none => simp [execute,hi,ha,hu] at h
        | some z =>
          obtain ⟨v,d⟩ := z
          simp only [execute,hi,Option.bind_eq_bind,Option.bind_some,ha,hu,Option.pure_def,
            Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨n,hn,hb⟩ := ih hu
          refine ⟨_,join (instruction q hi ha) hn,?_⟩
          have hs := progress ha
          rw [allowance,Nat.succ_mul,Nat.add_comm (_ * _)]
          exact Nat.add_le_add ((ticks_bound s i).trans (by omega))
            (hb.trans (Nat.mul_le_mul_left d (by omega)))

end FlatnessBits.ProgramChain
