/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BootControls
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.RoundLoader
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Berlekamp.Machine ANTLocal.Ch20.Berlekamp.B2Machine

/-- Snapshot of the input header. Its address is above the relocated basis
widths, so writing the latter cannot overwrite any unprocessed input. -/
abbrev vault (w : ℕ) := 65536*w

structure HeaderInput {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (count : ℕ) (s : State F) : Prop where
  here : s.pc=128
  live : s.status=.running
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1
  base : s.naturals 390=vault (f.natDegree+1)
  stride : s.naturals 391=f.natDegree+1
  rank : s.naturals 392=r
  blocks : s.naturals 393=count
  card : s.naturals 394=Fintype.card F
  widths : ∀ i < r, s.naturals (vault (f.natDegree+1)+4+i)=rowWidth g i
  coeffs : ∀ (i : Fin r) j, j<rowWidth g i →
    s.fields (archivedFieldBase (f.natDegree+1)+rowOffset g (f.natDegree+1) i+j)=(g i).coeff j
  draws : ∀ i : Fin r, s.fields (archivedFieldBase (f.natDegree+1)-r+i.val)=c i

def headerSetup : List NatCommand :=
  [.copy 300 391,.copy 301 394,.copy 302 392,
   .constant 403 16384,.add 303 392 392,.add 303 303 391,.mul 303 303 403,
   .constant 403 32,.add 303 303 403,
   .constant 304 512,.mul 304 304 391,.mul 304 304 391,
   .copy 305 391,.constant 306 80,.mul 306 306 391,
   .constant 307 82,.mul 307 307 391,.constant 308 83,.mul 308 308 391,
   .constant 400 4,.add 400 390 400,.copy 401 303,.copy 402 392]

def widthStep : List NatCommand :=
  [.load 405 400,.add 305 305 405,.add 400 400 ctlOne,.sub 402 402 ctlOne,
   .store 401 405,.add 401 401 ctlOne]

def widthsCode : Program :=
  [det (.branchNatEq 402 ctlZero 159 152)] ++
    (controlCode widthStep ++ [det (.jump 151)])

def drawPorts : List NatCommand :=
  [.sub moveSrc 304 392,.copy moveDst 307,.copy moveCount 392]

def headerCode : Program :=
  controlCode headerSetup ++ (widthsCode ++ (controlCode drawPorts ++
    (deterministic (moveCode 162) ++ [det (.jump 512)])))

@[simp] theorem headerCode_length : headerCode.length=41 := rfl

private structure Cursor {F : Type*} (s : State F) (src dst n sum : ℕ) : Prop where
  pc : s.pc=151
  live : s.status=.running
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1
  source : s.naturals 400=src
  target : s.naturals 401=dst
  left : s.naturals 402=n
  accumulator : s.naturals 305=sum

private abbrev Fixed (j : ℕ) : Prop := j≠400 ∧ j≠401 ∧ j≠402 ∧ j≠405 ∧ j≠305

private theorem width_cycle {F : Type*} [Field F] (P : Program) (s : State F) (src dst rem sum v : ℕ)
    (loc : Placed P 151 widthsCode) (h : Cursor s src dst (rem+1) sum)
    (large : 500<dst) (get : s.naturals src=v) :
    ∃ z, DetPath P s z 8 ∧ Cursor z (src+1) (dst+1) rem (sum+v) ∧
      z.naturals dst=v ∧ (∀ j, Fixed j → j≠dst → z.naturals j=s.naturals j) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  obtain ⟨gate,parts⟩ := placed_append loc
  obtain ⟨work,tail⟩ := placed_append parts
  have gf : P[151]?=some (det (.branchNatEq 402 ctlZero 159 152)) := gate 0 (by decide)
  have tf : P[158]?=some (det (.jump 151)) := tail 0 (by decide)
  let a : State F := {s with pc:=152}
  let b := controlState widthStep a
  let z : State F := {b with pc:=151}
  have g : DetPath P s a 1 := by
    simpa [h.left,h.zero,a] using eq_branch_run P s gf h.pc h.live
  have step : DetPath P a b 6 := control_run P 152 _ _ work rfl h.live
  have bf := controlledState_frame widthStep a
  have jump : DetPath P b z 1 := jump_run P b tf (by change 152+6=158;decide) h.live
  have db : s.naturals 401=dst := h.target
  have ident : b.naturals=Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update s.naturals
        405 v) 305 (sum+v)) 400 (src+1)) 402 rem) dst v) 401 (dst+1) := by
    have one : s.naturals 246=1 := h.one
    simp (disch:=omega) [b,a,controlState,widthStep,ctlOne,one,Function.update_of_ne,NatCommand.apply,NatCommand.effect,h.source,get,
      h.accumulator,h.left,h.one,h.target]
  have cf (j : ℕ) (fixed : Fixed j) (off : j≠dst) : z.naturals j=s.naturals j := by
    change b.naturals j=_
    rcases fixed with ⟨d₀,d₁,d₂,d₃,d₄⟩
    simp [ident,Function.update_of_ne,d₀,d₁,d₂,d₃,d₄,off]
  refine ⟨z,(g.trans step).trans jump,⟨rfl,h.live,?_,?_,?_,?_,?_,?_⟩,?_,cf,rfl,rfl,rfl⟩
  · exact (cf _ (by decide) (by change 245≠dst; omega)).trans h.zero
  · exact (cf _ (by decide) (by change 246≠dst; omega)).trans h.one
  all_goals simp (disch:=omega) [z,ident,Function.update_of_ne]

private theorem widths_run {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X])
    (P : Program) (s : State F) (W : ℕ)
    (loc : Placed P 151 widthsCode) (init : Cursor s (vault W+4) (archivedWidthBase W r) r W)
    (raw : ∀ i < r, s.naturals (vault W+4+i)=rowWidth g i)
    (low : 500<archivedWidthBase W r) (apart : archivedWidthBase W r+r ≤ vault W) :
    ∃ ticks z, DetPath P s z ticks ∧ z.pc=159 ∧ z.status=.running ∧
      z.naturals 305=rowOffset g W r ∧
      (∀ i < r, z.naturals (archivedWidthBase W r+i)=rowWidth g i) ∧
      (∀ j, Fixed j → (j<archivedWidthBase W r ∨ archivedWidthBase W r+r≤j) →
        z.naturals j=s.naturals j) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  let B := vault W
  let A := archivedWidthBase W r
  have loop (i : ℕ) (hi : i≤r) :
      ∃ ticks z, DetPath P s z ticks ∧ Cursor z (B+4+i) (A+i) (r-i) (rowOffset g W i) ∧
        (∀ j < i, z.naturals (A+j)=rowWidth g j) ∧
        (∀ j, Fixed j → (j<A ∨ A+i≤j) → z.naturals j=s.naturals j) ∧
        z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
    induction i with
    | zero =>
      exact ⟨0,s,.nil _,by simpa [rowOffset] using init,by simp,fun _ _ _ => rfl,rfl,rfl,rfl⟩
    | succ i ih =>
      obtain ⟨t,y,run,start,written,frame,fy,oy,sy⟩ := ih (by omega)
      let dst := A+i
      have high : 500<A+i := by omega
      have raw' : y.naturals (B+4+i)=rowWidth g i := by
        rw [frame _ (by dsimp [Fixed];omega) (Or.inr (by omega)),raw i (by omega)]
      have eq : r-i=(r-(i+1))+1 := by omega
      obtain ⟨z,one,atZ,word,untouched,fd,od,sd⟩ :=
        width_cycle P y (B+4+i) (A+i) (r-(i+1)) (rowOffset g W i) _ loc (eq ▸ start) high raw'
      refine ⟨_,z,run.trans one,by simpa only [rowOffset_succ,Nat.add_assoc] using atZ,?_,?_,
        fd.trans fy,od.trans oy,sd.trans sy⟩
      · intro j hj
        if same : j=i then simpa [same] using word else
          rw [untouched _ (by dsimp [Fixed]; omega) (by omega),written _ (by omega)]
      · intro j hj off
        exact (untouched _ hj (by omega)).trans (frame _ hj (by omega))
  obtain ⟨t,y,run,atY,rows,unchanged,fd,od,sd⟩ := loop r le_rfl
  obtain ⟨gate,_⟩ := placed_append loc
  have gf : P[151]?=some (det (.branchNatEq 402 ctlZero 159 152)) := gate 0 (by decide)
  let z : State F := {y with pc:=159}
  have last : DetPath P y z 1 := by
    simpa only [atY.left,Nat.sub_self,atY.zero,ite_true,z] using eq_branch_run P y gf atY.pc atY.live
  exact ⟨_,z,run.trans last,rfl,atY.live,atY.accumulator,rows,unchanged,fd,od,sd⟩

structure HeaderLoaded {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X])
    (g : Fin r → F[X]) (c : Fin r → F) (s z : State F) : Prop where
  here : z.pc=512
  live : z.status=.running
  basis : BasisStored f g z
  draws : ∀ i : Fin r, z.fields (drawBase (f.natDegree+1)+i.val)=c i
  controls : ∀ j, (390≤j ∧ j≤394) ∨ vault (f.natDegree+1)≤j → z.naturals j=s.naturals j
  outside : ∀ j, j<drawBase (f.natDegree+1) ∨ drawBase (f.natDegree+1)+r≤j → z.fields j=s.fields j
  charge : z.fieldOps=s.fieldOps
  space : z.fieldSpace≤max s.fieldSpace (archivedFieldBase (f.natDegree+1))

private structure SetupAt {F : Type*} (s : State F) (W r q : ℕ) : Prop where
  cursor : Cursor s (vault W+4) (archivedWidthBase W r) r W
  width : s.naturals 300=W
  order : s.naturals 301=q
  rank : s.naturals 302=r
  widthBase : s.naturals 303=archivedWidthBase W r
  fieldBase : s.naturals 304=archivedFieldBase W
  sample : s.naturals 306=sampleBase W
  draw : s.naturals 307=drawBase W
  temp : s.naturals 308=scalarTemp W

private theorem setup_regs {F : Type*} (s : State F) (W r q : ℕ)
    (hp : s.pc=128) (hl : s.status=.running) (zero : s.naturals ctlZero=0)
    (one : s.naturals ctlOne=1) (base : s.naturals 390=vault W)
    (width : s.naturals 391=W) (count : s.naturals 392=r) (card : s.naturals 394=q) :
    SetupAt (controlState headerSetup s) W r q := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | rfl
    | exact hl
    | simp [controlState,headerSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        zero,one,base,width,count,card,hp,hl,archivedWidthBase,archivedFieldBase,
        sampleBase,drawBase,scalarTemp, Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
        Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,two_mul]

private theorem setup_boundary {F : Type*} (s : State F) (j : ℕ)
    (apart : j<300 ∨ (308<j ∧ j<400) ∨ 403<j) :
    (controlState headerSetup s).naturals j=s.naturals j := by
  simp (disch:=omega) [controlState,headerSetup,NatCommand.apply,NatCommand.copy,
    NatCommand.effect,Function.update_of_ne]

theorem header_run {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X])
    (g : Fin r → F[X]) (c : Fin r → F) (count : ℕ) (P : Program) (s : State F)
    (loc : Placed P 128 headerCode) (h : HeaderInput f g c count s) (rle : r≤f.natDegree) :
    ∃ ticks z, DetPath P s z ticks ∧ HeaderLoaded f g c s z := by
  let W := f.natDegree+1
  let AW := archivedWidthBase W r
  let A := archivedFieldBase W
  have pw : 0<W := Nat.succ_pos _
  have rwid : r<W := Nat.lt_succ_of_le rle
  have low : 500<AW := by dsimp [AW,archivedWidthBase]; omega
  have sep : AW+r≤vault W := by dsimp [AW,archivedWidthBase,vault]; omega
  have linear : 512*W≤A := by
    change 512*W≤(512*W)*W
    simpa using Nat.mul_le_mul_left (512*W) (show 1≤W from pw)
  have safe : drawBase W+r≤A-r := by dsimp only [drawBase]; omega
  have sum : A-r+r=A := by omega
  obtain ⟨set,rest⟩ := placed_append loc
  obtain ⟨loop,rest⟩ := placed_append rest
  obtain ⟨pre,rest⟩ := placed_append rest
  obtain ⟨move,exit⟩ := placed_append rest
  let a := controlState headerSetup s
  have first : DetPath P s a 23 := control_run P 128 _ _ set h.here h.live
  have ini := setup_regs s W r (Fintype.card F) h.here h.live h.zero h.one h.base h.stride h.rank h.card
  have raws (i : ℕ) (hi : i<r) : a.naturals (vault W+4+i)=rowWidth g i :=
    (setup_boundary s _ (Or.inr (Or.inr (by dsimp only [vault];omega)))).trans (h.widths _ hi)
  obtain ⟨time,y,rel,pcL,liveL,span,rows,unchanged,fy,oy,sy⟩ :=
    widths_run g P a W loop ini.cursor raws low sep
  have old (j : ℕ) (fix : Fixed j) (off : j<AW ∨ AW+r≤j) :
      y.naturals j=a.naturals j := unchanged j fix off
  have ctl (j : ℕ) (fix : Fixed j) (off : j<AW ∨ AW+r≤j)
      (outside : j<300 ∨ (308<j ∧ j<400) ∨ 403<j) :
      y.naturals j=s.naturals j := (old j fix off).trans (setup_boundary _ _ outside)
  have yz : y.naturals ctlZero=0 := (ctl _ (by decide) (Or.inl (by change 245<AW;omega))
    (Or.inl (by decide))).trans h.zero
  have yo : y.naturals ctlOne=1 := (ctl _ (by decide) (Or.inl (by change 246<AW;omega))
    (Or.inl (by decide))).trans h.one
  have y392 : y.naturals 392=r := (ctl _ (by decide) (.inl (by omega)) (.inr (.inl (by decide)))).trans h.rank
  have y304 : y.naturals 304=A := (old _ (by decide) (.inl (by omega))).trans ini.fieldBase
  have y307 : y.naturals 307=drawBase W := (old _ (by decide) (.inl (by omega))).trans ini.draw
  let b := controlState drawPorts y
  have ports : DetPath P y b 3 := control_run P _ _ _ pre pcL liveL
  have bit : MoveAt b 162 (A-r) (drawBase W) r := by
    refine ⟨?_,liveL,?_,?_,?_,?_,?_⟩ <;>
      simp [b,drawPorts,controlState,NatCommand.apply,NatCommand.copy,NatCommand.effect,pcL,y304,
        y307,y392,yz,yo]
  have keepPorts (j : ℕ) (j₀ : j≠moveSrc) (j₁ : j≠moveDst) (j₂ : j≠moveCount) :
      b.naturals j=y.naturals j := by
    simp [b,drawPorts,controlState,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      Function.update_of_ne,j₀,j₁,j₂]
  obtain ⟨m,run,atM,keepMove,ops,space,copy,frame⟩ :=
    move_run P 162 (A-r) (drawBase W) r b move bit (Or.inr safe)
  let z : State F := {m with pc:=512}
  have fetch : P[168]?=some (det (.jump 512)) := exit 0 (by decide)
  have last : DetPath P m z 1 := jump_run P m fetch atM.pc atM.running
  have keep (j : ℕ) (n₀ : j≠moveSrc) (n₁ : j≠moveDst) (n₂ : j≠moveCount) :
      z.naturals j=y.naturals j := (keepMove j n₀ n₁ n₂).trans (keepPorts j n₀ n₁ n₂)
  have reg (j : ℕ) (hj : j∈([300,301,302,303,304,306,307,308]:List ℕ)) :
      z.naturals j=a.naturals j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    apply (keep _ (by dsimp only [moveSrc];omega) (by dsimp only [moveDst];omega)
      (by dsimp only [moveCount];omega)).trans
    exact old _ (by dsimp only [Fixed];omega) (.inl (by omega))
  have intact (j : ℕ) (outside : j<drawBase W ∨ drawBase W+r≤j) : z.fields j=s.fields j :=
    (frame _ outside).trans (congrFun fy j)
  refine ⟨_,z,(((first.trans rel).trans ports).trans run).trans last,⟨rfl,atM.running,?_,?_,?_,
    intact,ops.trans oy,?_⟩⟩
  · refine ⟨(reg _ (by decide)).trans ini.width,(reg _ (by decide)).trans ini.order,
      (reg _ (by decide)).trans ini.rank,(reg _ (by decide)).trans ini.widthBase,
      (reg _ (by decide)).trans ini.fieldBase,(keep _ (by decide) (by decide) (by decide)).trans span,
      (reg _ (by decide)).trans ini.sample,(reg _ (by decide)).trans ini.draw,
      (reg _ (by decide)).trans ini.temp,(keep _ (by decide) (by decide) (by decide)).trans yz,
      (keep _ (by decide) (by decide) (by decide)).trans yo,?_,?_⟩
    · intro i hi
      exact (keep _ (by change AW+i≠240;omega) (by change AW+i≠241;omega)
        (by change AW+i≠242;omega)).trans (rows i hi)
    · intro i j hj
      exact (intact _ (Or.inr (by change drawBase W+r≤A+rowOffset g W i+j;omega))).trans (h.coeffs i j hj)
  · intro i
    exact (copy i.val i.isLt).trans ((congrFun fy _).trans (h.draws i))
  · intro j hj
    have bound : (390≤j ∧ j≤394) ∨ vault W≤j := hj
    have large : 390≤j := by omega
    apply (keep j (by change j≠240;omega) (by change j≠241;omega) (by change j≠242;omega)).trans
    apply ctl j <;> first | dsimp only [Fixed]; omega | omega
  · have leD : drawBase W+r≤A := by omega
    rw [sum,max_eq_left leD] at space
    change m.fieldSpace≤max s.fieldSpace A
    exact space.trans (max_le_max_right _ (le_of_eq sy))

end ANTLocal.Ch20.Berlekamp.RoundLoader
