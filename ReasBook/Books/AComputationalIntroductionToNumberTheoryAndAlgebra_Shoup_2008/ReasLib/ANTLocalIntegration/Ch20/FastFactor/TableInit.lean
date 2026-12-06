/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableLoopLayout
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
import Mathlib.Tactic

/-! Enter the DDF loop from its completed high tables and a low copy of the
original polynomial. The setup computes every bank address with natural RAM
instructions and initializes the empty output streams. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open EdFComplexity Polynomial ANTLocal.Computation.FieldRAM DdfMachine DistinctDegree EDFMachine

def tableInitControls : List NatCommand :=
  [.constant 62 0,.constant 63 1,.add 61 60 62,.constant 65 0,.add 72 60 63,
   .constant 90 2,.mul 66 72 90,.add 66 66 90,.constant 90 13,.mul 82 60 90,
   .constant 90 11,.add 82 82 90,.sub 91 64 63,.mul 91 91 72,.add 83 82 91,
   .constant 86 0,.constant 87 0,.constant 90 0,.add 94 66 62]

def tableInitEnd : List NatCommand := [.constant 62 0,.constant 63 1]
def tableInitCode (e : ℕ) : ANTLocal.Computation.FieldRAM.Program := (tableInitControls.map NatCommand.emit) ++
  (tableMoveCode (e+19) 72 90 72 true ++ (tableMoveCode (e+30) 94 90 72 true ++ tableInitEnd.map NatCommand.emit))

attribute [local irreducible] run

theorem table_init_run {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : DdfLoop F) (P : ANTLocal.Computation.FieldRAM.Program)
    (x : Input F) (t e : ℕ) (w : TableLayout) (N : w.degree=D.f.natDegree) (G H : ℕ → F[X])
    (site : ∀ j < 43, P[e+j]?=(tableInitCode e)[j]?) (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (deg : (run P x t).naturals 60=w.degree) (block : (run P x t).naturals 64=w.m)
    (input : ∀ i < w.n, (run P x t).fields i=D.f.coeff i)
    (giant : ∀ j, 0 < j → j < w.m → ∀ i < w.n, (run P x t).fields (w.A+(j-1)*w.n+i)=(G j).coeff i)
    (baby : ∀ j, j < w.m → ∀ i < w.n, (run P x t).fields (w.B+j*w.n+i)=(H j).coeff i) :
    ∃ ticks, let st := run P x (t+ticks)
             TableReady st (e+43) w (ddfInit D) G H ∧ st.fieldOps=(run P x t).fieldOps ∧
             st.fieldSpace≤max (run P x t).fieldSpace w.cap := by
  obtain ⟨setup,tail⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (tableInitCode e).length,_ from site)
  obtain ⟨move1,tail⟩ := table_placed_parts tail
  obtain ⟨move2,finish⟩ := table_placed_parts tail
  let t0 := t+19
  have ran := table_controls_run P x tableInitControls t e setup pc live
  change run P x t0=_ at ran
  obtain ⟨ep,el,ef,eo,es⟩ := controlledState_frame tableInitControls (run P x t)
  rw [←ran] at ep el ef eo es
  let z := run P x t0
  have info : TableRegs z w w.degree 0 ∧ z.naturals 86=0 ∧ z.naturals 87=0 ∧ z.naturals 90=0 ∧ z.naturals 94=w.U := by
    dsimp only [z];rw [ran]
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
      simp [controlState,tableInitControls,NatCommand.apply,NatCommand.effect,deg,block,
        TableLayout.n,TableLayout.U,TableLayout.A,TableLayout.B,factorFieldBase] <;> omega
  obtain ⟨r0,empty1,empty2,zero,u⟩ := info
  have U : w.U=2*w.n+2 := rfl
  have A := table_move_run P x t0 (e+19) 72 90 72 w.n 0 w.n true (by decide) (by decide) (by decide)
    (fun _ => Or.inr (by omega)) move1 (ep.trans (by rw [pc];rfl)) (el.trans live) r0.row zero r0.row
  have B := table_move_run P x _ (e+30) 94 90 72 w.U 0 w.n true (by decide) (by decide) (by decide)
    (fun _ => Or.inr (by omega)) move2 A.pc A.live
    ((A.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans u)
    ((A.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero)
    ((A.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r0.row)
  let t2 := ((t0+5)+(6*w.n+1)+5)+(6*w.n+1)
  have fin := table_controls_run P x tableInitEnd t2 (e+41) finish B.pc B.live
  change run P x (t2+2)=_ at fin
  let st := run P x (t2+2)
  have ff : st.fields=(run P x t2).fields := by dsimp [st];rw [fin];rfl
  have keep (r : ℕ) (h62 : r≠62) (h63 : r≠63) (h67 : r≠67) (h68 : r≠68) (h69 : r≠69) : st.naturals r=z.naturals r := by
    have a := B.regs r h62 h63 h67 h68 h69
    have b := A.regs r h62 h63 h67 h68 h69
    have eq : st.naturals r=(run P x t2).naturals r := by
      dsimp only [st];rw [fin];simp [controlState,tableInitEnd,NatCommand.apply,NatCommand.effect,Function.update_of_ne,h62,h63]
    exact eq.trans (a.trans b)
  have regs : TableRegs st w (ddfInit D).f.natDegree (ddfInit D).k := by
    change TableRegs st w D.f.natDegree 0
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r0.degree
    · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (r0.residual.trans N)
    · dsimp only [st];rw [fin];rfl
    · dsimp only [st];rw [fin];rfl
    · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r0.block
    · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r0.index
    · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r0.source
    · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r0.row
    · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r0.giant
    · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r0.baby
  have lowA (i : ℕ) (hi : i < w.n) := (A.frame i (Or.inl hi)).trans ((congrFun ef i).trans (input i hi))
  have top (j : ℕ) (hj : w.U+w.n≤j) : st.fields j=(run P x t).fields j :=
    (congrFun ff j).trans ((B.frame j (Or.inr hj)).trans ((A.frame j (Or.inr (by omega))).trans (congrFun ef j)))
  have ub := w.before_output
  have bound := w.table_start
  have mem : TableBanks st w D.f G H := by
    refine ⟨fun i hi => (congrFun ff i).trans ((B.frame i (Or.inl (by omega))).trans (lowA i hi)),?_,?_,
      fun j hj jm i hi => (top _ (by omega)).trans (giant j hj jm i hi),
      fun j hj i hi => (top _ (by omega)).trans (baby j hj i hi)⟩
    · intro i hi
      have read : (run P x (t0+5+(6*w.n+1))).fields (w.n+i)=z.fields i := by simpa using A.out i hi
      exact (congrFun ff _).trans ((B.frame _ (Or.inl (by omega))).trans (read.trans ((congrFun ef i).trans (input i hi))))
    · intro i hi
      have read : (run P x t2).fields (w.U+i)=(run P x (t0+5+(6*w.n+1))).fields i := by simpa using B.out i hi
      exact (congrFun ff _).trans (read.trans (lowA i hi))
  have rows : TableStored st w.degree (ddfInit D).L := by
    exact ⟨(keep 86 (by decide) (by decide) (by decide) (by decide) (by decide)).trans empty1,
      (keep 87 (by decide) (by decide) (by decide) (by decide) (by decide)).trans empty2,
      by simp [ddfInit,factorFields],by simp [ddfInit,factorNaturals]⟩
  have time : t+(t2+2-t)=t2+2 := by dsimp [t2,t0];omega
  refine ⟨t2+2-t,?_⟩;dsimp only;rw [time]
  refine ⟨⟨?_,?_,regs,mem,rows⟩,?_,?_⟩
  · rw [fin];change (run P x t2).pc+1+1=e+43;rw [show (run P x t2).pc=e+41 from B.pc]
  · rw [fin];exact B.live
  · rw [fin];change (run P x t2).fieldOps=_;exact B.ops.trans (A.ops.trans eo)
  · rw [fin];change (run P x t2).fieldSpace≤_
    have wa := A.space;have wb := B.space
    simp only [if_true,Nat.zero_add] at wa wb
    dsimp only [t2];omega

end ANTLocal.Ch20.FastFactor
