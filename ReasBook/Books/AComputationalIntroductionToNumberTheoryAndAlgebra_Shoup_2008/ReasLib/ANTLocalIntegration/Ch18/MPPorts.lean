/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundLayout
import Mathlib.Tactic.IntervalCases
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal

/-- Registers above 150 that must survive the scalar kernel are odd.
The consecutive high temporary buffers have scalar sizes bounded by one span. -/
def highPorts : List NatCommand :=
  [.mul 161 155 197,.mul 149 157 197,.add 165 163 149,.add 167 165 149,
   .constant 149 8,.mul 169 157 149,.add 171 169 157,.add 173 171 157,.add 175 173 157,
   .add 177 175 157,.add 179 177 157,.add 181 179 157,.add 183 181 157,.add 185 183 157,
   .constant 149 24,.mul 189 157 149,.mul 191 151 197]

structure env (s : State F) (ell M : ℕ) extends fixed s ell M where
  rows : s.naturals 161=2*min M ell
  accumulator : s.naturals 165=polyAddr ell M
  savedFilter : s.naturals 167=filterAddr ell M
  buffer : ∀ i<9, s.naturals (169+2*i)=(8+i)*span ell M
  cap : s.naturals 189=capacity ell M
  stride : s.naturals 191=2*ell

theorem env.frame {s z : State F} {ell M : ℕ} (v : env s ell M)
    (same : ∀ j, 151≤j → j≤197 → Odd j → j≠159 → z.naturals j=s.naturals j) : env z ell M := by
  have key (i : ℕ) (hi : i<9) : 151≤169+2*i ∧ 169+2*i≤197 ∧ Odd (169+2*i) ∧ 169+2*i≠159 :=
    ⟨by omega,by omega,⟨84+i,by omega⟩,by omega⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals try
    first | exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.columns |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.original |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.bound |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.size |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.matrix |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.full |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.zero |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.one |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.two |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.rows |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.accumulator |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.savedFilter |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.cap |
      exact (same _ (by decide) (by decide) (by decide) (by decide)).trans v.stride
  intro i hi
  obtain ⟨a,b,c,d⟩:=key i hi
  exact (same _ a b c d).trans (v.buffer i hi)

theorem install_ports (s : State F) {ell M : ℕ} (h : fixed s ell M) :
    env (controlState highPorts s) ell M ∧ (controlState highPorts s).naturals 159=s.naturals 159 := by
  let y:=controlState highPorts s
  have no : ∀ j, (j=151 ∨ j=153 ∨ j=155 ∨ j=157 ∨ j=159 ∨ j=163 ∨ j=187 ∨ j=193 ∨ j=195 ∨ j=197) →
      y.naturals j=s.naturals j := by
    intro j choices
    rcases choices with h|h|h|h|h|h|h|h|h|h <;> subst j <;> rfl
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,by rfl⟩
  all_goals try first | exact (no _ (by decide)).trans h.columns | exact (no _ (by decide)).trans h.original |
    exact (no _ (by decide)).trans h.bound | exact (no _ (by decide)).trans h.size |
    exact (no _ (by decide)).trans h.matrix | exact (no _ (by decide)).trans h.full |
    exact (no _ (by decide)).trans h.zero | exact (no _ (by decide)).trans h.one |
    exact (no _ (by decide)).trans h.two
  · change s.naturals 155*s.naturals 197=_; rw [h.bound,h.two,Nat.mul_comm]
  · change s.naturals 163+s.naturals 157*s.naturals 197=_; rw [h.matrix,h.size,h.two]; unfold matrixAddr polyAddr; omega
  · change (s.naturals 163+s.naturals 157*s.naturals 197)+s.naturals 157*s.naturals 197=_
    rw [h.matrix,h.size,h.two]; unfold matrixAddr filterAddr; omega
  · intro i hi
    have H:=h.size
    interval_cases i <;> simp [highPorts,controlState,NatCommand.apply,NatCommand.effect,H] <;> omega
  · change s.naturals 157*24=_; rw [h.size,Nat.mul_comm]; rfl
  · change s.naturals 151*s.naturals 197=_; rw [h.columns,h.two,Nat.mul_comm]

/-- A uniform space bound for every finite controller array. -/
structure dimensions (ell M : ℕ) : Prop where
  cols : 0<ell
  degree : 0<M
  size : 0<span ell M
  prefix_length : 2*min M ell*ell ≤ 2*M*ell
  cols_lt : ell<span ell M
  rows_lt : 2*min M ell+4<span ell M
  scalar_room : 4*min M ell+4≤span ell M

theorem dims (ell M : ℕ) (e : 0<ell) (m : 0<M) : dimensions ell M := by
  have l : ell≤ M*ell := Nat.le_mul_of_pos_left _ m
  have mm : M≤M*ell := Nat.le_mul_of_pos_right _ e
  have two : 2*M*ell=2*(M*ell) := by ring
  refine ⟨e,m,?_,prefix_le ell M,?_,?_,?_⟩ <;> dsimp [span] <;> omega

end ANTLocal.Ch18.MPReal
