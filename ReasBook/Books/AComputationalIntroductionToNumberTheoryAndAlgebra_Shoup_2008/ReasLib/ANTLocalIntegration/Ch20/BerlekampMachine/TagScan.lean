/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.MultiplicityTest
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TagTable
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Tag
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine SfdTransfer Handoff B2Machine

def readBlock : List NatCommand := [.load 37 45,.add 51 45 63,.load 53 51]
def advanceBlock : List NatCommand := [.mul 55 37 63,.add 35 35 55,.add 45 45 65,.sub 47 47 61]
def scan (e resume : ℕ) : Program := [det (.branchNatEq 47 49 (e+179) (e+1))] ++
   (controlCode readBlock ++ (MultiplicityTest.code (e+4) (e+173) ++
    ([det (.branchNatEq 26 49 (e+174) resume)] ++ (controlCode advanceBlock ++
      deterministic [.jump e,.natConst 53 0,.jump resume]))))

private theorem test_length (e resume : ℕ) : (MultiplicityTest.code e resume).length=169 := by
  simp only [MultiplicityTest.code,List.length_append,bankCode_length]
  rfl

structure Ports {F : Type*} (e d B A H r w U : ℕ) (s : State F) : Prop where
  pc : s.pc=e
  live : s.status=.running
  degree : s.naturals 31=d
  factor : s.naturals 33=B
  block : s.naturals 35=A
  width : s.naturals 39=w
  temp : s.naturals 41=U
  header : s.naturals 45=H
  left : s.naturals 47=r
  zero : s.naturals 49=0
  one : s.naturals 61=1
  four : s.naturals 63=4
  eight : s.naturals 65=8

def OuterFrame {F : Type*} (s z : State F) : Prop :=
  ∀ i, 67 ≤ i → (i<101 ∨ 115 < i) → z.naturals i=s.naturals i

/-- Scan the complete SFD block list. The position of the first genuine
divisor controls the return; all earlier negative tests are actually run. -/
theorem scan_run {F : Type*} [Field F] [Fintype F] (P : Program) (e resume cap d B w U : ℕ)
    (p : F[X]) (loc : Placed P e (scan e resume)) (monic : p.Monic) (deg : p.natDegree=d)
    (dw : d≤w) (low : B+d+1≤U) (room : U+w+3≤cap)
    (bs : List (F[X]×ℕ)) (A H : ℕ) (s : State F) (cfg : Ports e d B A H bs.length w U s)
    (finite : FiniteMemory s) (fit : s.fieldSpace≤2*cap) (odd : A%2=1) (high : 115 < H)
    (space : A+4*(blockData bs).length+4*w+1≤2*cap)
    (widths : ∀ b∈bs,b.1.natDegree+1≤w) (cells : Cells s A H bs)
    (factor : ∀ i<d,s.fields (2*(B+i))=p.coeff i) :
    ∃ n z, DetPath P s z n ∧ z.pc=resume ∧ z.status=.running ∧ z.naturals 53=multiplicityTag p bs ∧
      OuterFrame s z ∧ (∀ i,z.fields (2*i+1)=s.fields (2*i+1)) ∧
      (∀ i,i<U → z.fields (2*i)=s.fields (2*i)) ∧
      z.fieldOps≤s.fieldOps+bs.length*(2*d*w+d) ∧ z.fieldSpace≤2*cap := by
  classical
  obtain ⟨decision,rest⟩ := placed_append loc
  obtain ⟨loadLoc,rest⟩ := placed_append rest
  obtain ⟨tryLoc,rest⟩ := placed_append rest
  obtain ⟨matchLoc,rest⟩ := placed_append rest
  obtain ⟨advLoc,tail⟩ := placed_append rest
  simp only [List.length_singleton,show (controlCode readBlock).length=3 from rfl,
    show (controlCode advanceBlock).length=4 from rfl,test_length] at matchLoc advLoc tail
  have beginAt : P[e]?=some (det (.branchNatEq 47 49 (e+179) (e+1))) := by simpa using decision 0 (by simp)
  have select : P[e+173]?=some (det (.branchNatEq 26 49 (e+174) resume)) := matchLoc 0 (by simp)
  have again : P[e+178]?=some (det (.jump e)) := tail 0 (by change 0<3;decide)
  have emptyFlag : P[e+179]?=some (det (.natConst 53 0)) := tail 1 (by change 1<3;decide)
  have emptyJump : P[e+180]?=some (det (.jump resume)) := tail 2 (by change 2<3;decide)
  induction bs generalizing A H s with
  | nil =>
    have begin := eq_branch_run P s beginAt cfg.pc cfg.live
    rw [if_pos (cfg.left.trans cfg.zero.symm)] at begin
    let a := {s with pc:=e+179}
    let b := FieldRAM.nextNat a 53 0
    have clear : DetPath P a b 1 := DetPath.one emptyFlag (by simp [a,b,FieldRAM.step,cfg.live,det_fetch emptyFlag])
    have endPath := jump_run P b emptyJump rfl cfg.live
    refine ⟨_,_,begin.trans (clear.trans endPath),rfl,cfg.live,?_,?_,fun _ => rfl,fun _ _ => rfl,?_,fit⟩
    · simp [b,FieldRAM.nextNat,multiplicityTag]
    · intro i floor _
      change Function.update s.naturals 53 0 i=s.naturals i
      exact Function.update_of_ne (by omega) _ _
    · simp [b,FieldRAM.nextNat,a]
  | cons hd xs ih =>
    rcases hd with ⟨a,k⟩
    let len := a.natDegree+1
    have total : (blockData ((a,k)::xs)).length=len+(blockData xs).length := by
      change (polynomialCoefficients a++blockData xs).length=_
      rw [List.length_append];simp only [polynomialCoefficients,List.length_ofFn,len]
    have inRange : len≤w := widths (a,k) (List.mem_cons_self ..)
    obtain ⟨H0,H1,aa,table⟩ := cells
    have begin := eq_branch_run P s beginAt cfg.pc cfg.live
    rw [if_neg (by rw [cfg.left,cfg.zero];simp)] at begin
    let b := {s with pc:=e+1}
    let t := controlState readBlock b
    have loading : DetPath P b t 3 := control_run P _ readBlock b loadLoc rfl cfg.live
    have tn (i) (i37 : i≠37) (i51 : i≠51) (i53 : i≠53) : t.naturals i=s.naturals i := by
      simp [t,b,readBlock,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,i37,i51,i53]
    have n37 : t.naturals 37=len := by
      simp [t,b,readBlock,controlState,NatCommand.apply,NatCommand.effect,cfg.header,H0,len]
    have n53 : t.naturals 53=k := by
      simp (disch := omega) [t,b,readBlock,controlState,NatCommand.apply,NatCommand.effect,cfg.header,cfg.four,H1,Function.update_of_ne]
    have setup : MultiplicityTest.Inputs d B A len w U a p t := ⟨(tn _ (by decide) (by decide) (by decide)).trans cfg.degree,
      (tn _ (by decide) (by decide) (by decide)).trans cfg.factor,(tn _ (by decide) (by decide) (by decide)).trans cfg.block,n37,
      (tn _ (by decide) (by decide) (by decide)).trans cfg.width,(tn _ (by decide) (by decide) (by decide)).trans cfg.temp,aa,factor⟩
    have front := begin.trans loading
    obtain ⟨m,u,attempt,atU,go,flag,nkeep,oddFields,lowFields,cost,peak⟩ := MultiplicityTest.test P (e+4) (e+173)
      cap d B A len w U a p t tryLoc rfl cfg.live (finite_after_path front finite) fit setup monic deg rfl dw inRange low odd
      (by omega) room
    have before := front.trans attempt
    have u0 : u.naturals 49=0 := (nkeep _ (by decide) (by decide)).trans ((tn _ (by decide) (by decide) (by decide)).trans cfg.zero)
    have u37 : u.naturals 37=len := (nkeep _ (by decide) (by decide)).trans n37
    have u53 : u.naturals 53=k := (nkeep _ (by decide) (by decide)).trans n53
    have nf (i) (floor : 28 ≤ i) (pass : i<101 ∨ 115 < i) (i37 : i≠37) (i51 : i≠51) (i53 : i≠53) :
        u.naturals i=s.naturals i := (nkeep i floor pass).trans (tn i i37 i51 i53)
    have jump := eq_branch_run P u select atU go
    have charge : u.fieldOps≤s.fieldOps+(2*d*w+d) := by
      change u.fieldOps≤s.fieldOps+(2*d*(w-d)+d) at cost
      have := Nat.mul_le_mul_left (2*d) (Nat.sub_le w d)
      omega
    by_cases divides : p∣a
    · rw [if_neg (by rw [flag,if_pos divides,u0];decide)] at jump
      refine ⟨_,_,before.trans jump,rfl,go,?_,?_,oddFields,lowFields,?_,peak⟩
      · simpa [multiplicityTag,divides] using u53
      · intro i floor pass;exact nf _ (by omega) pass (by omega) (by omega) (by omega)
      · change u.fieldOps≤s.fieldOps+(xs.length+1)*(2*d*w+d)
        rw [Nat.add_mul];omega
    · rw [if_pos (by rw [flag,if_neg divides,u0])] at jump
      let v := {u with pc:=e+174}
      let y := controlState advanceBlock v
      have ypath : DetPath P v y 4 := control_run P (e+174) advanceBlock v advLoc rfl go
      have pcY : y.pc=e+178 := by simp [y,v,advanceBlock,controlState,NatCommand.apply]
      have restart := jump_run P y again pcY go
      let z := {y with pc:=e}
      have localPath : DetPath P s z _ := before.trans (jump.trans (ypath.trans restart))
      have yn (i) (i55 : i≠55) (i35 : i≠35) (i45 : i≠45) (i47 : i≠47) : z.naturals i=u.naturals i := by
        simp [z,y,v,advanceBlock,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,i55,i35,i45,i47]
      have u35 := (nf 35 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cfg.block
      have u45 := (nf 45 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cfg.header
      have u47 := (nf 47 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cfg.left
      have u61 := (nf 61 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cfg.one
      have u63 := (nf 63 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cfg.four
      have u65 := (nf 65 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cfg.eight
      have stable (i : ℕ) (floor : 67 ≤ i) (pass : i<101 ∨ 115 < i) : z.naturals i=s.naturals i :=
        (yn i (by omega) (by omega) (by omega) (by omega)).trans (nf _ (by omega) pass (by omega) (by omega) (by omega))
      have newA : z.naturals 35=A+4*len := by
        simp [z,y,v,advanceBlock,controlState,NatCommand.apply,NatCommand.effect,u35,u37,u63,Nat.mul_comm]
      have newH : z.naturals 45=H+8 := by simp [z,y,v,advanceBlock,controlState,NatCommand.apply,NatCommand.effect,u45,u65]
      have newL : z.naturals 47=xs.length := by simp [z,y,v,advanceBlock,controlState,NatCommand.apply,NatCommand.effect,u47,u61]
      have next : Ports e d B (A+4*len) (H+8) xs.length w U z := by
        refine ⟨rfl,go,?_,?_,newA,?_,?_,newH,newL,?_,?_,?_,?_⟩
        all_goals first | exact (yn _ (by decide) (by decide) (by decide) (by decide)).trans u0
                        | exact (yn _ (by decide) (by decide) (by decide) (by decide)).trans u61
                        | exact (yn _ (by decide) (by decide) (by decide) (by decide)).trans u63
                        | exact (yn _ (by decide) (by decide) (by decide) (by decide)).trans u65
                        | (refine (yn _ (by decide) (by decide) (by decide) (by decide)).trans ((nf _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ?_);first | exact cfg.degree | exact cfg.factor | exact cfg.width | exact cfg.temp)
      have nextCells := cells_move s z (A+4*len) (H+8) xs table (by omega) (by omega)
        (fun i hi => stable i (by omega) (Or.inr hi)) oddFields
      obtain ⟨n,last,rest,atEnd,alive,tagged,carry,ff,ef,used,mem⟩ := ih _ _ z next
        (finite_after_path localPath finite) peak (by omega) (by omega) (by omega)
        (fun b hb => widths _ (List.mem_cons_of_mem _ hb)) nextCells
        (fun i hi => (lowFields (B+i) (by omega)).trans (factor i hi))
      refine ⟨_,last,localPath.trans rest,atEnd,alive,?_,fun i h p => (carry i h p).trans (stable i h p),
        fun i => (ff i).trans (oddFields i),fun i hi => (ef i hi).trans (lowFields i hi),?_,mem⟩
      · simpa [multiplicityTag,divides] using tagged
      · change last.fieldOps≤s.fieldOps+(xs.length+1)*(2*d*w+d)
        change last.fieldOps≤u.fieldOps+xs.length*(2*d*w+d) at used
        rw [Nat.add_mul];omega
end ANTLocal.Ch20.Berlekamp.Tag
end
