/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableMove
import Mathlib.Tactic

/-! Restore the input banks for the next DDF degree after an exact quotient.
The normalized divisor may first be appended to the output stream. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation.FieldRAM EDFMachine

/-- Split the instruction placement of two adjacent program segments. -/
theorem table_placed_parts {α : Type*} {P a b : List α} {e : ℕ}
    (h : ∀ j < (a++b).length, P[e+j]?=(a++b)[j]?) :
    (∀ j < a.length, P[e+j]?=a[j]?) ∧
    (∀ j < b.length, P[e+a.length+j]?=b[j]?) := by
  constructor
  · intro j hj
    rw [h _ (by simp;omega),List.getElem?_append_left hj]
  · intro j hj
    rw [Nat.add_assoc,h _ (by simp;omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

def tableReloadSetup : List NatCommand :=
  [.constant 90 0,.add 91 66 8,.sub 92 72 8,.add 93 8 90,.add 94 66 90]

def tableReloadCode (e : ℕ) : ANTLocal.Computation.FieldRAM.Program :=
  (tableReloadSetup.map NatCommand.emit) ++ (tableMoveCode (e+5) 90 91 92 true ++
  (tableMoveCode (e+16) 92 90 93 false ++ (tableMoveCode (e+27) 72 90 72 true ++
   tableMoveCode (e+38) 94 90 72 true)))

attribute [local irreducible] run

/-- Copy the quotient into the low bank, zero-pad it, and rebuild both the
GCD's second input bank and the protected residual backup. No field
operations are charged. Metadata and the high table/output areas survive. -/
theorem table_reload_run {F : Type*} [Field F] [Fintype F] (P : ANTLocal.Computation.FieldRAM.Program)
    (x : Input F) (t e n U k : ℕ) (g : F[X]) (le : k ≤ n) (separate : 2*n ≤ U)
    (fit : g.degree < (n-k : ℕ)) (site : ∀ j < 49, P[e+j]?=(tableReloadCode e)[j]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (rn : (run P x t).naturals 72=n) (ru : (run P x t).naturals 66=U)
    (rk : (run P x t).naturals 8=k)
    (input : ∀ i < n-k, (run P x t).fields (U+(k+i))=g.coeff i) :
    ∃ ticks, let s := run P x t
             let z := run P x (t+ticks)
             z.pc=e+49 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
             z.fieldSpace ≤ max s.fieldSpace (U+n) ∧
             (∀ i < n, z.fields i=g.coeff i ∧ z.fields (n+i)=g.coeff i ∧ z.fields (U+i)=g.coeff i) ∧
             (∀ i, U+n ≤ i → z.fields i=s.fields i) ∧
             (∀ r, r ≠ 62 → r ≠ 63 → r ≠ 67 → r ≠ 68 → r ≠ 69 → r ≠ 90 → r ≠ 91 → r ≠ 92 → r ≠ 93 → r ≠ 94 →
               z.naturals r=s.naturals r) := by
  have split := @table_placed_parts _ P _ _ e (show ∀ j < (tableReloadCode e).length, _ from site)
  obtain ⟨head,tail⟩ := split
  obtain ⟨s1,tail⟩ := table_placed_parts tail
  obtain ⟨s2,tail⟩ := table_placed_parts tail
  obtain ⟨s3,s4⟩ := table_placed_parts tail
  let T0 := t+5
  have headRun := table_controls_run P x tableReloadSetup t e head pc live
  change run P x T0 = controlState tableReloadSetup (run P x t) at headRun
  obtain ⟨p0,l0,f0,o0,w0⟩ := controlledState_frame tableReloadSetup (run P x t)
  rw [←headRun] at p0 l0 f0 o0 w0
  have info : (run P x T0).naturals 90=0 ∧ (run P x T0).naturals 91=U+k ∧
      (run P x T0).naturals 92=n-k ∧ (run P x T0).naturals 93=k ∧
      (run P x T0).naturals 94=U ∧ (run P x T0).naturals 72=n := by
    rw [headRun]; simp [controlState,tableReloadSetup,NatCommand.apply,NatCommand.effect,rk,ru,rn]
  obtain ⟨r90,r91,r92,r93,r94,r72⟩ := info
  have A := table_move_run P x T0 (e+5) 90 91 92 0 (U+k) (n-k) true (by decide) (by decide) (by decide)
    (fun _ => Or.inl (by omega)) s1 (p0.trans (by rw [pc];rfl)) (l0.trans live) r90 r91 r92
  have B := table_move_run P x _ (e+16) 92 90 93 (n-k) 0 k false (by decide) (by decide) (by decide)
    (by simp) s2 A.pc A.live ((A.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r92)
    ((A.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r90)
    ((A.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r93)
  have keep2 (r : ℕ) (hr : 69 < r) := (B.regs r (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    (A.regs r (by omega) (by omega) (by omega) (by omega) (by omega))
  have C := table_move_run P x _ (e+27) 72 90 72 n 0 n true (by decide) (by decide) (by decide)
    (fun _ => Or.inr (by omega)) s3 B.pc B.live ((keep2 _ (by decide)).trans r72)
    ((keep2 _ (by decide)).trans r90) ((keep2 _ (by decide)).trans r72)
  have keep3 (r : ℕ) (hr : 69 < r) := (C.regs r (by omega) (by omega) (by omega) (by omega) (by omega)).trans (keep2 r hr)
  have D := table_move_run P x _ (e+38) 94 90 72 U 0 n true (by decide) (by decide) (by decide)
    (fun _ => Or.inr (by omega)) s4 C.pc C.live ((keep3 _ (by decide)).trans r94)
    ((keep3 _ (by decide)).trans r90) ((keep3 _ (by decide)).trans r72)
  let T1 := (T0+5)+(6*(n-k)+1)
  let T2 := (T1+5)+(6*k+1)
  let T3 := (T2+5)+(6*n+1)
  let T4 := (T3+5)+(6*n+1)
  have lowB i (hi : i < n) : (run P x T2).fields i=g.coeff i := by
    by_cases small : i < n-k
    · rw [B.frame i (Or.inl small)]
      have h := A.out i small
      simpa [f0,Nat.add_assoc,input i small] using h
    · let j := i-(n-k)
      have ji : n-k+j=i := by dsimp [j];omega
      have h := B.out j (by dsimp [j];omega)
      have zero : g.coeff i=0 := coeff_eq_zero_of_degree_lt (fit.trans_le (Nat.cast_le.mpr (by omega)))
      simpa [ji,zero] using h
  have lowC i (hi : i < n) : (run P x T3).fields i=g.coeff i := (C.frame i (Or.inl hi)).trans (lowB i hi)
  have secondC i (hi : i < n) : (run P x T3).fields (n+i)=g.coeff i := by
    have moved : (run P x T3).fields (n+i)=(run P x T2).fields i := by simpa using C.out i hi
    exact moved.trans (lowB i hi)
  have tick : t+(T4-t)=T4 := by dsimp [T4,T3,T2,T1,T0];omega
  refine ⟨T4-t,?_⟩
  dsimp only
  rw [tick]
  refine ⟨D.pc,D.live,D.ops.trans (C.ops.trans (B.ops.trans (A.ops.trans o0))),?_,?_,?_,?_⟩
  · have wa := A.space; have wb := B.space; have wc := C.space; have wd := D.space
    simp only [Bool.false_eq_true,if_false,if_true,Nat.zero_add] at wa wb wc wd
    dsimp only [T4,T3,T2,T1]
    omega
  · intro i hi
    exact ⟨(D.frame i (Or.inl (by omega))).trans (lowC i hi),
      (D.frame (n+i) (Or.inl (by omega))).trans (secondC i hi),by
        have moved : (run P x T4).fields (U+i)=(run P x T3).fields i := by simpa using D.out i hi
        exact moved.trans (lowC i hi)⟩
  · intro i hi
    exact (D.frame i (Or.inr hi)).trans ((C.frame i (Or.inr (by omega))).trans
      ((B.frame i (Or.inr (by omega))).trans ((A.frame i (Or.inr (by omega))).trans (congrFun f0 i))))
  · intro r h62 h63 h67 h68 h69 h90 h91 h92 h93 h94
    rw [D.regs r h62 h63 h67 h68 h69,C.regs r h62 h63 h67 h68 h69,B.regs r h62 h63 h67 h68 h69,
      A.regs r h62 h63 h67 h68 h69,headRun]
    simp [controlState,tableReloadSetup,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      h90,h91,h92,h93,h94]

end ANTLocal.Ch20.FastFactor
