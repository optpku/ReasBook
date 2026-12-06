/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundVault
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundSource
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Sampling
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.RoundVault
open Polynomial ANTLocal.Computation EDFMachine Machine B2Machine
open FieldRAM (initial)

def ports : List NatCommand :=
  [.sub 390 3 2, .constant 395 65536, .div 391 390 395,
   .constant ctlZero 0,.constant ctlOne 1,.load 394 390,
   .add 395 390 ctlOne,.load 392 395,.add 395 395 ctlOne,.load 393 395,
   .mul 396 391 391,.constant 395 512,.mul moveDst 395 396,.sub moveDst moveDst 392,
   .constant 395 4,.mul moveCount 395 396,.constant moveSrc 0]

def frontCode : Program := beginCode ++ (loopCode 30 ++
  (controlCode ports ++ (deterministic (moveCode 53) ++ [det (.jump 128)])))

theorem length_front : frontCode.length=60 := rfl

structure Raw {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (c : Fin r → F) (H : Finset F[X]) (z : State F) : Prop where
  pc : z.pc=128
  live : z.status=.running
  zero : z.naturals ctlZero=0
  one : z.naturals ctlOne=1
  vault : z.naturals 390=base (f.natDegree+1)
  width : z.naturals 391=f.natDegree+1
  rank : z.naturals 392=r
  count : z.naturals 393=H.card
  card : z.naturals 394=Fintype.card F
  header : ∀ j, 4≤j → j < 4+r+H.card →
    z.naturals (base (f.natDegree+1)+j)=(initial (b2RoundInput f g c H)).naturals j
  data : ∀ j, j < (b2RoundInput f g c H).fields.length →
    z.fields (archivedFieldBase (f.natDegree+1)-r+j)=(initial (b2RoundInput f g c H)).fields j
  memory : FiniteMemory z
  space : z.fieldSpace ≤ maxSpace f.natDegree
  ops : z.fieldOps=0

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
private theorem ports_ready {F : Type*} (s a : State F) (W q r h : ℕ)
    (a0 : At a s 36 W q r h (4+r+h)) (big : 500 < base W) :
    let b := controlState ports a
    MoveAt b 53 0 (archivedFieldBase W-r) (4*(W*W)) ∧
    b.naturals 390=base W ∧ b.naturals 391=W ∧ b.naturals 392=r ∧
    b.naturals 393=h ∧ b.naturals 394=q ∧
    ∀ j, base W ≤ j → b.naturals j=a.naturals j := by
  have num : base W/65536=W := by simp [base]
  dsimp only
  refine ⟨⟨?_,a0.live,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [(controlledState_frame ports a).1,a0.pc]; rfl
  all_goals try intro j large
  all_goals simp (disch:=omega) [controlState,ports,NatCommand.apply,NatCommand.effect,
    a0.dest,a0.index,num,a0.rank,a0.count,a0.card,Function.update_of_ne,
    archivedFieldBase,moveSrc,moveDst,moveCount,ctlZero,ctlOne,Nat.add_assoc] <;>
    try ring

set_option maxHeartbeats 1400000 in
theorem snapshots {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (c : Fin r → F) (H : Finset F[X]) (P : Program) (site : Placed P 0 frontCode)
    (mf : f.Monic) (sf : Squarefree f) (pos : 0<f.natDegree) (hb : ValidBasis f g)
    (agenda : BlockAgenda f H.toList) :
    ∃ t z, DetPath P (initial (b2RoundInput f g c H)) z t ∧ Raw f g c H z := by
  classical
  let W := f.natDegree+1
  let q := Fintype.card F
  let h := H.card
  let inp := b2RoundInput f g c H
  let s := initial inp
  have count : h≤f.natDegree := by simpa [h] using agenda.slotCount
  have rank := r_le_degree mf sf hb
  have rp := r_positive mf sf hb pos
  have widths (i : ℕ) (hi : i<r) : rowWidth g i ≤ W :=
    (validBasis_row_width mf pos hb i hi).trans (Nat.le_succ _)
  have bound := span_in_work_bound rank widths
  have big : 5+r+h<base W := by dsimp [base,W];omega
  have high : 500<base W := by dsimp [base,W];omega
  have Wsq : W ≤ W*W := Nat.le_mul_self W
  have fieldSize := RoundSource.fieldSize f g c H agenda
  have fit : inp.fields.length ≤ 4*(W*W) := by
    change (b2RoundInput f g c H).fields.length ≤ _
    rw [fieldSize]
    change rowOffset g W r ≤ W^2 at bound
    rw [pow_two] at bound
    dsimp [W] at *; omega
  have archive : archivedFieldBase W=512*(W*W) := by dsimp [archivedFieldBase];ring
  have apart : 4*(W*W) ≤ archivedFieldBase W-r := by rw [archive]; dsimp [W] at *;omega
  have spaceLimit : maxSpace f.natDegree=520*(W*W) := by simp [maxSpace,W,pow_two]
  obtain ⟨bootSite,rest⟩ := placed_append site
  obtain ⟨loopSite,rest⟩ := placed_append rest
  obtain ⟨setSite,rest⟩ := placed_append rest
  obtain ⟨moveSite,jumpSite⟩ := placed_append rest
  obtain ⟨a,started,av,af,aw,ao⟩ := boot P s W q r h bootSite rfl rfl
    (original_modulus_length f g c H) (original_card f g c H) (original_rank f g c H)
    (original_factorCount f g c H) big
  obtain ⟨b,t,copyPath,bv,bf,bw,bo⟩ := copy P a s 30 W q r h 5 (4+r+h-5)
    loopSite av (by decide) (by omega) big
  let m := controlState ports b
  have setPath : DetPath P b m 17 := control_run P 36 ports b setSite bv.pc bv.live
  obtain ⟨entry,vault,wide,rankReg,countReg,cardReg,keep⟩ := ports_ready s b W q r h bv high
  obtain ⟨n,moved,exit,frame,cost,space,data,_⟩ := move_run P 53 0 (archivedFieldBase W-r) (4*(W*W))
    m moveSite entry (.inl (by simpa using apart))
  let z := {n with pc:=128}
  have jumpAt : Placed P 59 [det (.jump 128)] := jumpSite
  have donePath : DetPath P n z 1 := jump_run P n (by simpa using jumpAt 0 (by decide)) exit.pc exit.running
  have path := (((started.trans copyPath).trans setPath).trans moved).trans donePath
  have mm : FiniteMemory s := FiniteMemory.initial inp
  refine ⟨_,z,path,⟨rfl,exit.running,exit.zero,exit.one,
    (frame 390 (by decide) (by decide) (by decide)).trans vault,
    (frame 391 (by decide) (by decide) (by decide)).trans wide,
    (frame 392 (by decide) (by decide) (by decide)).trans rankReg,
    (frame 393 (by decide) (by decide) (by decide)).trans countReg,
    (frame 394 (by decide) (by decide) (by decide)).trans cardReg,?_,?_,finite_after path mm,?_,?_⟩⟩
  · intro j lo hi
    change n.naturals (base W+j)=_
    exact (frame _ (by dsimp [moveSrc];omega) (by dsimp [moveDst];omega) (by dsimp [moveCount];omega)).trans
      ((keep _ (by omega)).trans (bv.saved j lo hi))
  · intro j hj
    have dj := data j (lt_of_lt_of_le hj fit)
    change n.fields _=s.fields _
    rw [dj]
    change b.fields (0+j)=_
    rw [bf,af,Nat.zero_add]
  · change n.fieldSpace ≤ _
    apply space.trans
    change max b.fieldSpace _ ≤ _
    rw [bw,aw]
    change max inp.fields.length _ ≤ _
    rw [spaceLimit,archive]
    omega
  · change n.fieldOps=0
    rw [cost]
    change b.fieldOps=0
    rw [bo,ao]
    rfl

end ANTLocal.Ch20.Berlekamp.RoundVault
end
