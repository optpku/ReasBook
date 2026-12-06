/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TagScan
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.FactorRows
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Tag
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine SfdTransfer Handoff B2Machine

def enterScan : List NatCommand := [.load 99 87,.sub 31 99 93,.add 33 89 91,.add 35 77 91,
  .add 39 67 91,.add 41 79 91,.add 45 75 91,.add 47 69 91,.constant 49 0,.constant 61 1,.constant 63 4,.constant 65 8]
def tagAdvance : List NatCommand := [.add 51 87 93,.add 51 51 93,.store 51 53,.add 87 87 95,.add 89 89 99,.sub 85 85 93]
def allCode (e resume : ℕ) : Program := [det (.branchNatEq 85 91 resume (e+1))] ++
   (controlCode enterScan ++ (scan (e+13) (e+194) ++ (controlCode tagAdvance ++ [det (.jump e)])))

private theorem scan_size (e r : ℕ) : (scan e r).length=181 := by
  simp only [scan,MultiplicityTest.code,List.length_append,List.length_singleton,bankCode_length]
  rfl

structure GlobalPorts {F : Type*} (e w r A H U X B N : ℕ) (s : State F) : Prop where
  pc : s.pc=e
  live : s.status=.running
  width : s.naturals 67=w
  blocks : s.naturals 69=r
  header : s.naturals 75=H
  archive : s.naturals 77=A
  workspace : s.naturals 79=U
  count : s.naturals 85=N
  cursor : s.naturals 87=X
  factor : s.naturals 89=B
  zero : s.naturals 91=0
  one : s.naturals 93=1
  four : s.naturals 95=4

theorem all_run {F : Type*} [Field F] [Fintype F] (P : Program) (e resume cap w A H U : ℕ)
    (bs : List (F[X]×ℕ)) (loc : Placed P e (allCode e resume))
    (widths : ∀ b∈bs,b.1.natDegree+1 ≤ w) (odd : A%2=1) (high : 115 < H)
    (space : A+4*(blockData bs).length+4*w+1 ≤ 2*cap) (room : U+w+3 ≤ cap)
    (xs : List F[X]) (B X : ℕ) (s : State F) (cfg : GlobalPorts e w bs.length A H U X B xs.length s)
    (finite : FiniteMemory s) (fit : s.fieldSpace ≤ 2*cap) (separate : H+8*bs.length ≤ X)
    (low : B+RadicalProduct.widthSum xs ≤ U) (cells : Cells s A H bs) (rows : Rows s B X xs)
    (monic : ∀ p∈xs, p.Monic ∧ p.natDegree ≤ w) :
    ∃ n z, DetPath P s z n ∧ z.pc=resume ∧ z.status=.running ∧ Tagged z X bs xs ∧
      (∀ j, 115 < j → (∀ i,i < xs.length → j≠X+4*i+2) → z.naturals j=s.naturals j) ∧
      (∀ j, j=71 ∨ j=73 ∨ j=83 → z.naturals j=s.naturals j) ∧
      (∀ i,z.fields (2*i+1)=s.fields (2*i+1)) ∧ (∀ i,i < U → z.fields (2*i)=s.fields (2*i)) ∧
      z.fieldOps ≤ s.fieldOps+bs.length*(2*w+1)*RadicalProduct.degSum xs ∧ z.fieldSpace ≤ 2*cap := by
  classical
  obtain ⟨br,body⟩ := placed_append loc
  obtain ⟨pre,body⟩ := placed_append body
  obtain ⟨loopLoc,body⟩ := placed_append body
  obtain ⟨advance,exitLoc⟩ := placed_append body
  simp only [List.length_singleton,show (controlCode enterScan).length=12 from rfl,scan_size,
    show (controlCode tagAdvance).length=6 from rfl] at advance exitLoc
  have first : P[e]?=some (det (.branchNatEq 85 91 resume (e+1))) := by simpa using br 0 (by simp)
  have again : P[e+200]?=some (det (.jump e)) := exitLoc 0 (by simp)
  induction xs generalizing B X s with
  | nil =>
    have exit := eq_branch_run P s first cfg.pc cfg.live
    rw [if_pos (cfg.count.trans cfg.zero.symm)] at exit
    exact ⟨1,_,exit,rfl,cfg.live,trivial,fun _ _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,
      by simp [RadicalProduct.degSum],fit⟩
  | cons p ps ih =>
    obtain ⟨pm,dw⟩ := monic p (by simp)
    obtain ⟨wid,base,tailRows⟩ := rows
    let W := p.natDegree+1
    have len : RadicalProduct.widthSum (p::ps)=W+RadicalProduct.widthSum ps := rfl
    have brpath := eq_branch_run P s first cfg.pc cfg.live
    rw [if_neg (by rw [cfg.zero,cfg.count];simp)] at brpath
    let a := {s with pc:=e+1}
    let t := controlState enterScan a
    have prepar : DetPath P a t 12 := control_run P (e+1) enterScan a pre rfl cfg.live
    have ts (i : ℕ) (hi : 67 ≤ i) (i99 : i≠99) : t.naturals i=s.naturals i := by
      simp (disch := omega) [t,a,enterScan,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
    have n99 : t.naturals 99=W := by simp [t,a,enterScan,controlState,NatCommand.apply,NatCommand.effect,cfg.cursor,wid,W]
    have ready : Ports (e+13) p.natDegree B A H bs.length w U t := by
      constructor <;> simp [t,a,enterScan,controlState,NatCommand.apply,NatCommand.effect,cfg.cursor,cfg.one,cfg.zero,cfg.factor,
        cfg.archive,cfg.width,cfg.workspace,cfg.header,cfg.blocks,cfg.live,wid]
    have prefixPath := brpath.trans prepar
    have tcells := cells_move s t A H bs cells odd high (fun i h => ts i (by omega) (by omega)) (fun _ => rfl)
    obtain ⟨k,u,tried,atU,live,tag,frame,oddf,evenf,cost,mem⟩ := scan_run P (e+13) (e+194) cap p.natDegree B w U p
      loopLoc pm rfl dw (by dsimp [W] at *;omega) room bs A H t ready (finite_after_path prefixPath finite) fit
      odd high space widths tcells (fun i hi => base i (by omega))
    have n99u : u.naturals 99=W := (frame 99 (by decide) (by decide)).trans n99
    have us (i : ℕ) (hi : 67 ≤ i) (i99 : i≠99) (reg : i < 101 ∨ 115 < i) : u.naturals i=s.naturals i :=
      (frame _ hi reg).trans (ts _ hi i99)
    have ux := (us 87 (by decide) (by decide) (by decide)).trans cfg.cursor
    have uo := (us 93 (by decide) (by decide) (by decide)).trans cfg.one
    have uf := (us 95 (by decide) (by decide) (by decide)).trans cfg.four
    have ub := (us 89 (by decide) (by decide) (by decide)).trans cfg.factor
    have uc := (us 85 (by decide) (by decide) (by decide)).trans cfg.count
    let y := controlState tagAdvance u
    have adv : DetPath P u y 6 := control_run P (e+194) tagAdvance u advance atU live
    have pcY : y.pc=e+200 := by simp [y,tagAdvance,controlState,NatCommand.apply,atU]
    have back := jump_run P y again pcY live
    let z := {y with pc:=e}
    have path : DetPath P s z _ := prefixPath.trans (tried.trans (adv.trans back))
    have Xhi : 115 < X := by omega
    have store (i) (i51 : i≠51) (i85 : i≠85) (i87 : i≠87) (i89 : i≠89) :
        z.naturals i=Function.update u.naturals (X+2) (multiplicityTag p bs) i := by
      simp (disch := omega) [z,y,tagAdvance,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
        ux,uo,tag,i51,i85,i87,i89]
      by_cases eq : i=X+2
      · subst i;simp
      · simp (disch := omega) [Function.update_of_ne]
    have small (i : ℕ) (lo : 67 ≤ i) (hi : i < 85 ∨ i=91 ∨ i=93 ∨ i=95) : z.naturals i=s.naturals i := by
      rw [store _ (by omega) (by omega) (by omega) (by omega),Function.update_of_ne (by omega)]
      exact us _ lo (by omega) (by omega)
    have outside (i : ℕ) (large : 115 < i) (diff : i≠X+2) : z.naturals i=s.naturals i := by
      rw [store _ (by omega) (by omega) (by omega) (by omega),Function.update_of_ne diff]
      exact us _ (by omega) (by omega) (by omega)
    have result : z.naturals (X+2)=multiplicityTag p bs := by
      rw [store _ (by omega) (by omega) (by omega) (by omega),Function.update_self]
    have moreCfg : GlobalPorts e w bs.length A H U (X+4) (B+W) ps.length z := by
      refine ⟨rfl,live,(small _ (by decide) (by decide)).trans cfg.width,(small _ (by decide) (by decide)).trans cfg.blocks,
        (small _ (by decide) (by decide)).trans cfg.header,(small _ (by decide) (by decide)).trans cfg.archive,
        (small _ (by decide) (by decide)).trans cfg.workspace,?_,?_,?_,(small _ (by decide) (by decide)).trans cfg.zero,
        (small _ (by decide) (by decide)).trans cfg.one,(small _ (by decide) (by decide)).trans cfg.four⟩
      all_goals simp (disch := omega) [z,y,tagAdvance,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,ux,uo,uf,ub,uc,n99u]
    have nextCells := cells_move_below s z A H bs cells odd (fun i h1 h2 => outside _ (by omega) (by omega)) oddf
    have nextRows := rows_move s z (B+W) (X+4) ps tailRows (fun i _ => outside _ (by omega) (by omega))
      (fun i h => evenf _ (by omega))
    obtain ⟨n,last,rest,pc,ok,tagged,hf,mf,off,eff,ops,sp⟩ := ih (B+W) (X+4) z moreCfg
      (finite_after_path path finite) mem (by omega) (by omega) nextCells nextRows (fun a h => monic _ (List.mem_cons_of_mem _ h))
    refine ⟨_,last,path.trans rest,pc,ok,⟨?_,?_,tagged⟩,?_,?_,fun i => (off i).trans (oddf i),
      fun i h => (eff i h).trans (evenf i h),?_,sp⟩
    · exact (hf _ Xhi (fun j _ => by omega)).trans ((outside _ Xhi (by omega)).trans wid)
    · exact (hf _ (by omega) (fun j _ => by omega)).trans result
    · intro j h away
      apply (hf j h (fun i hi => ?_)).trans (outside j h (by simpa only [Nat.mul_zero,Nat.add_zero] using away 0 (by simp)))
      have := away (i+1) (by simp [hi]);omega
    · intro i keys
      exact (mf i keys).trans (small i (by rcases keys with h|h|h <;> omega) (by rcases keys with h|h|h <;> omega))
    · change u.fieldOps ≤ s.fieldOps+bs.length*(2*p.natDegree*w+p.natDegree) at cost
      change last.fieldOps ≤ u.fieldOps+bs.length*(2*w+1)*RadicalProduct.degSum ps at ops
      change last.fieldOps ≤ s.fieldOps+bs.length*(2*w+1)*(p.natDegree+RadicalProduct.degSum ps)
      nlinarith only [cost,ops]
end ANTLocal.Ch20.Berlekamp.Tag
end
