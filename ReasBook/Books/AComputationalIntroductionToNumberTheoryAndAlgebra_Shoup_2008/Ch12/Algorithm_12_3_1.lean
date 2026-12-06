/-
Authors: Yankun Wang
-/

module
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
/-! Algorithm 12.3.1: the complete Jacobi loop, including both sign changes
and the n=1/zero exit. Finite traces specify the unbounded loop without an
unproved termination oracle in computational data. -/
@[expose] public section
namespace ANTLocal.Ch12.JacobiLoop
structure State where
  a : ℤ
  n : ℕ
  sign : ℤ
def step (s : State) : Sum ℤ State :=
  let a := (s.a % (s.n : ℤ)).toNat
  if a = 0 then .inl (if s.n = 1 then s.sign else 0) else
    let h := padicValNat 2 a
    let oddPart := a / 2^h
    let sign₁ := if h % 2 ≠ 0 ∧ s.n % 8 ≠ 1 ∧ s.n % 8 ≠ 7 then -s.sign else s.sign
    let sign₂ := if oddPart % 4 ≠ 1 ∧ s.n % 4 ≠ 1 then -sign₁ else sign₁
    .inr ⟨(s.n : ℤ), oddPart, sign₂⟩
def run : ℕ → State → Option ℤ
  | 0, _ => none
  | fuel+1, s => match step s with | .inl out => some out | .inr next => run fuel next
theorem jacobi_loop_correct (a : ℤ) (n : ℕ) (hn : Odd n) (hn₀ : 0 < n) :
    ∃ fuel, run fuel ⟨a,n,1⟩ = some (jacobiSym a n) := by sorry
end ANTLocal.Ch12.JacobiLoop
