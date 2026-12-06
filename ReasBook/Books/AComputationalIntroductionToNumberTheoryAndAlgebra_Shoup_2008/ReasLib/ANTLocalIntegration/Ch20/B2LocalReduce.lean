/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Theorem_17_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
import Mathlib.Tactic

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch20.Berlekamp.LocalReduction

def shift (n : ℕ) : Instr → Instr
  | .jump p => .jump (n+p)
  | .branchNatEq a b p q => .branchNatEq a b (n+p) (n+q)
  | .branchNatLt a b p q => .branchNatLt a b (n+p) (n+q)
  | .branchFieldZero a p q => .branchFieldZero a (n+p) (n+q)
  | op => op

private def shifted {F : Type*} (n : ℕ) (s : State F) : State F := {s with pc := n+s.pc}

private theorem step_shift {F : Type*} [Field F] (pre body : Program) (s : State F) :
    step (pre ++ body.map (shift pre.length)) (shifted pre.length s) =
      shifted pre.length (step body s) := by
  classical
  have fetch : (pre ++ body.map (shift pre.length))[pre.length+s.pc]? =
      body[s.pc]?.map (shift pre.length) := by
    rw [List.getElem?_append_right (by omega)]
    simp
  by_cases live : s.status = .running
  · simp only [step,shifted,live,ne_eq,not_true_eq_false,if_false,fetch]
    cases h : body[s.pc]? with
    | none => rfl
    | some i =>
      cases i <;> simp [shift, nextNat, nextField, touch, Nat.add_assoc,live] <;> (split <;> simp_all)
  · simp [step,shifted,live]

def pre : Program := [.natConst 3 0,.natAdd 0 1 3,.natAdd 1 2 3,.natConst 2 0]

def code : Program := pre ++ ANTLocal.Ch17.LongRemainder.denseRemainderProgram.map (shift pre.length)

private theorem dispatch {F : Type*} [Field F] (ell a b : ℕ) (xs : List F) (t : ℕ) :
    run code ⟨[ell,a,b],xs⟩ (4+t) = shifted 4
      (run ANTLocal.Ch17.LongRemainder.denseRemainderProgram ⟨[a,b],xs⟩ t) := by
  induction t with
  | zero =>
    simp only [Nat.add_zero,run,step,initial,code,pre,List.cons_append,List.nil_append,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Nat.reduceAdd,ne_eq,not_true_eq_false,
      if_false, nextNat,Option.getD_some,Function.update_self]
    unfold shifted
    congr 1
    funext j
    match j with
    | 0 | 1 | 2 | 3 | k+4 => simp [Function.update]
  | succ t ih =>
    rw [show 4+(t+1)=(4+t)+1 by omega,run,ih,run]
    exact step_shift pre ANTLocal.Ch17.LongRemainder.denseRemainderProgram _

theorem computes {F : Type*} [Field F] (ell : ℕ) (g h : F[X])
    (length : g.natDegree+1 ≤ ell) (hm : h.Monic) (hp : 0 < h.natDegree) :
    ∃ out : Output F, polynomialOutput out (g %ₘ h) ∧
      ANTLocal.Ch17.Fast.OperationsWithin code (polynomialInput [ell] [g,h])
        out (9*(ell:ℝ)*h.natDegree) := by
  obtain ⟨out,decoded,header,t,ops,space,ran,bound,_⟩ :=
    ANTLocal.Ch17.LongRemainder.denseRemainderProgram_computes g h hm.ne_zero
  refine ⟨out,⟨header,?_⟩,t+4,ops,space,?_,?_⟩
  · simpa [Polynomial.modByMonic_eq_mod _ hm] using decoded
  · rw [Nat.add_comm t 4]
    change (run code _ _).status = _ ∧ _
    simp only [polynomialInput,List.map_cons,List.map_nil,List.cons_append,List.nil_append] at *
    rw [dispatch]
    exact ran
  · have steps : g.natDegree+1+1-(h.natDegree+1) ≤ ell := by omega
    have h1 := Nat.mul_le_mul_left (2*(h.natDegree+1)+3) steps
    have h2 := Nat.mul_le_mul_right ell (show 2*(h.natDegree+1)+3 ≤ 7*h.natDegree by omega)
    have h3 := Nat.mul_le_mul_left ell (show 1 ≤ h.natDegree from hp)
    have pad : g.natDegree+1+1 ≤ 2*(ell*h.natDegree) := by
      simp only [Nat.mul_one] at h3
      omega
    have final : ops ≤ 9*ell*h.natDegree := calc
      _ ≤ (2*(h.natDegree+1)+3)*(g.natDegree+1+1-(h.natDegree+1))+(g.natDegree+1+1) := by simpa only [Nat.add_assoc] using bound
      _ ≤ (7*h.natDegree)*ell + 2*(ell*h.natDegree) := Nat.add_le_add (h1.trans h2) pad
      _ = _ := by ring
    exact_mod_cast final

end ANTLocal.Ch20.Berlekamp.LocalReduction
end
