/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RadicalProduct
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.RadicalProduct
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine Polynomial
open FieldRAM (initial nextField touch)

def init : List NatCommand := [.constant 8 1,.constant 10 0,.add 9 401 401,.add 11 9 9,.add 5 11 9]
def guard : List NatCommand := [.constant ctlOne 1,.sub 6 8 ctlOne,.sub 6 10 6]
def loadWidth : List NatCommand := [.constant 7 402,.add 7 7 6,.load 0 7]
def outputPorts : List NatCommand := [.constant ctlZero 0,.constant ctlOne 1,.copy moveSrc 9,
  .constant moveDst 0,.copy moveCount 8]
def outputLengths : List NatCommand := [.constant 0 0,.copy 1 8]

def productTape : Program := controlCode init ++ [det (.fieldConst 9 1)] ++ controlCode guard ++
  [det (.branchNatEq 6 400 57 10)] ++ controlCode loadWidth ++ iteration 13 ++
  [det (.jump 6)] ++ controlCode outputPorts ++ deterministic (moveCode 62) ++
  controlCode outputLengths ++ [det .halt]
def productCode : FieldRAM.Program := RandomFieldRAM.deterministicCode productTape

private def safe (i : Instr) : Bool := match i with
  | .natConst dst _ | .natAdd dst _ _ | .natSub dst _ _ | .natMul dst _ _ |
    .natDiv dst _ _ | .natMod dst _ _ | .natLoad dst _ => dst<400
  | .natStore _ _ => false
  | _ => true

private theorem code_safe : productCode.all safe = true := by decide

private theorem high_step {F : Type*} [Field F] (s : State F) (i : ℕ) (hi : 400 ≤ i) :
    (FieldRAM.step productCode s).naturals i=s.naturals i := by
  classical
  rw [FieldRAM.step]; split
  · rfl
  · cases rd : productCode[s.pc]? with
    | none => rfl
    | some op =>
      have sm := List.all_eq_true.mp code_safe op (List.mem_of_getElem? rd)
      cases op <;> dsimp only <;> simp only [safe,decide_eq_true_eq] at sm <;>
        first | contradiction | rfl | exact Function.update_of_ne (by omega) _ _ | split <;> rfl

theorem header_preserved {F : Type*} [Field F] (I : FieldRAM.Input F) (t i : ℕ) (hi : 400 ≤ i) :
    (FieldRAM.run productCode I t).naturals i=(initial I).naturals i := by
  induction t with
  | zero => rfl
  | succ t ih => exact (high_step _ _ hi).trans ih

private theorem init_loc : Placed productTape 0 (controlCode init) := by
  intro i hi
  change i < 5 at hi
  interval_cases i <;> rfl
private theorem guard_loc : Placed productTape 6 (controlCode guard) := by
  intro i hi
  change i < 3 at hi
  interval_cases i <;> rfl
private theorem load_loc : Placed productTape 10 (controlCode loadWidth) := by
  intro i hi
  change i < 3 at hi
  interval_cases i <;> rfl
private theorem iteration_loc : Placed productTape 13 (iteration 13) := by
  intro i hi
  change i < 43 at hi
  interval_cases i <;> rfl
private theorem output_loc : Placed productTape 57 (controlCode outputPorts) := by
  intro i hi
  change i < 5 at hi
  interval_cases i <;> rfl
private theorem move_loc : Placed productTape 62 (deterministic (moveCode 62)) := by
  intro i hi
  change i < 6 at hi
  interval_cases i <;> rfl
private theorem sizes_loc : Placed productTape 68 (controlCode outputLengths) := by
  intro i hi
  change i < 2 at hi
  interval_cases i <;> rfl

def widthSum {F : Type*} [Field F] (bs : List F[X]) : ℕ := (bs.map fun b => b.natDegree+1).sum
def degSum {F : Type*} [Field F] (bs : List F[X]) : ℕ := (bs.map natDegree).sum

def BlocksAt {F : Type*} [Field F] (μ : ℕ → F) (base : ℕ) : List F[X] → Prop
  | [] => True
  | b::bs => (∀ i<b.natDegree+1, μ (base+i)=b.coeff i) ∧
              BlocksAt μ (base+(b.natDegree+1)) bs

private theorem blocks_frame {F : Type*} [Field F] {μ ν : ℕ → F}
    (base bound : ℕ) (bs : List F[X]) (before : ∀ i<bound,ν i=μ i)
    (fits : base+widthSum bs≤bound) (h : BlocksAt μ base bs) : BlocksAt ν base bs := by
  induction bs generalizing base with
  | nil => trivial
  | cons b bs ih =>
    change (∀ i<_, _) ∧ _ at h ⊢
    change base+(b.natDegree+1+widthSum bs)≤bound at fits
    exact ⟨fun i hi => (before _ (by omega)).trans (h.1 i hi),ih _ (by omega) h.2⟩

structure AtGuard {F : Type*} [Field F] (s : State F) (w m ptr : ℕ) (a : F[X]) : Prop where
  pc : s.pc=6
  live : s.status=.running
  width : s.naturals 8=m
  left : s.naturals 9=2*w
  source : s.naturals 10=ptr
  dest : s.naturals 11=4*w
  tmp : s.naturals 5=6*w
  acc : ∀ i<m, s.fields (2*w+i)=a.coeff i

structure AtOut {F : Type*} [Field F] (s : State F) (w m : ℕ) (a : F[X]) : Prop where
  pc : s.pc=57
  live : s.status=.running
  width : s.naturals 8=m
  left : s.naturals 9=2*w
  acc : ∀ i<m,s.fields (2*w+i)=a.coeff i

private theorem guard_test {F : Type*} [Field F] {w m ptr k r : ℕ} {a : F[X]} (s : State F)
    (ready : AtGuard s w m ptr a) (index : ptr=k+(m-1)) (count : s.naturals 400=r) :
    let u := controlState guard s
    let z : State F := {u with pc:=if k=r then 57 else 10}
    DetPath productTape s z 4 ∧ z.status=.running ∧ z.naturals 6=k ∧
    (∀ i, i≠6 → i≠ctlOne → z.naturals i=s.naturals i) ∧ z.fields=s.fields ∧
    z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  let u := controlState guard s
  let z : State F := {u with pc:=if k=r then 57 else 10}
  have p := control_run productTape 6 guard s guard_loc ready.pc ready.live
  have up : u.pc=9 := by change s.pc+1+1+1=9;rw [ready.pc]
  have idx : u.naturals 6=k := by
    simp [u,guard,controlState,NatCommand.apply,NatCommand.effect,ctlOne,ready.width,ready.source,index]
  have uc : u.naturals 400=r := count
  have pick : productTape[9]?=some (det (.branchNatEq 6 400 57 10)) := rfl
  have step : DetPath productTape u z 1 :=
    DetPath.one (up.symm ▸ pick) (by
      simp [FieldRAM.step,show u.status=.running from ready.live,up,det_fetch pick,idx,uc,z])
  refine ⟨p.trans step,ready.live,idx,?_,rfl,rfl,rfl⟩
  intro i h6 h1
  simp [z,u,guard,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,h6,h1]

attribute [local irreducible] FieldRAM.run

theorem sweep {F : Type*} [Field F] (I : FieldRAM.Input F) (bs : List F[X])
    (t w m ptr k r : ℕ) (a : F[X]) (start : AtGuard (FieldRAM.run productCode I t) w m ptr a)
    (index : ptr=k+(m-1)) (count : k+bs.length=r) (header : (initial I).naturals 400=r)
    (sizes : ∀ i : Fin bs.length, (initial I).naturals (402+(k+i.val))=(bs.get i).natDegree+1)
    (inputs : BlocksAt (FieldRAM.run productCode I t).fields ptr bs)
    (width : a.natDegree<m) (sum : m+degSum bs≤w) (fits : ptr+widthSum bs≤2*w) :
    ∃ dt, let z := FieldRAM.run productCode I (t+dt)
      AtOut z w (m+degSum bs) (a*bs.prod) ∧
      z.fieldOps ≤ (FieldRAM.run productCode I t).fieldOps+2*w*widthSum bs ∧
      z.fieldSpace ≤ max (FieldRAM.run productCode I t).fieldSpace (6*w+1) := by
  induction bs generalizing t m ptr k a with
  | nil =>
    have same : k=r := by simpa using count
    let s := FieldRAM.run productCode I t
    let u := controlState guard s
    let z : State F := {u with pc:=if k=k then 57 else 10}
    obtain ⟨path,go,idx,keep,vf,vo,vs⟩ := guard_test s start index ((header_preserved I t 400 le_rfl).trans (header.trans same.symm))
    have eq : FieldRAM.run productCode I (t+4)=z := advance_path I path rfl
    refine ⟨4,?_⟩
    rw [eq]
    simp only [degSum,widthSum,List.map_nil,List.sum_nil,Nat.add_zero,List.prod_nil,mul_one,
      Nat.mul_zero]
    refine ⟨⟨by simp [z],go,(keep 8 (by decide) (by decide)).trans start.width,
      (keep 9 (by decide) (by decide)).trans start.left,fun i hi => (congrFun vf _).trans (start.acc i hi)⟩,
      vo.le,vs.le.trans (le_max_left _ _)⟩
  | cons b bs ih =>
    let s := FieldRAM.run productCode I t
    let u := controlState guard s
    let v : State F := {u with pc:=if k=r then 57 else 10}
    let x := controlState loadWidth v
    have rem : k≠r := by simp at count;omega
    obtain ⟨gpath,glive,idx,keep,gfields,gops,gspace⟩ := guard_test s start index
      ((header_preserved I t 400 le_rfl).trans header)
    have vp : v.pc=10 := by simp [v,rem]
    have inx : v.naturals 6=k := idx
    have slot : v.naturals (402+k)=b.natDegree+1 := by
      rw [keep _ (by omega) (by unfold ctlOne;omega),header_preserved I t _ (by omega)]
      simpa using sizes ⟨0,by simp⟩
    have loadPath := control_run productTape 10 loadWidth v load_loc vp glive
    have xTime : FieldRAM.run productCode I (t+7)=x := advance_path I (gpath.trans loadPath) rfl
    have xRaw : FieldRAM.run (RandomFieldRAM.deterministicCode productTape) I (t+7)=x := xTime
    have n : x.naturals 0=b.natDegree+1 := by
      simp [x,loadWidth,controlState,NatCommand.apply,NatCommand.effect,inx]
      simpa [Function.update_of_ne (by omega : 402+k≠7)] using slot
    have xl (j : ℕ) (j0 : j≠0) (j7 : j≠7) (j6 : j≠6) (j1 : j≠ctlOne) : x.naturals j=s.naturals j := by
      change (controlState loadWidth v).naturals j=_
      simp [loadWidth,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,j0,j7]
      exact keep j j6 j1
    have remains : m+(b.natDegree+degSum bs)≤w := sum
    have room : ptr+(b.natDegree+1+widthSum bs)≤2*w := fits
    have atX : IterationInput x 13 m (b.natDegree+1) (2*w) ptr (4*w) (6*w) a b := by
      refine ⟨?_,glive,(xl 8 (by decide) (by decide) (by decide) (by decide)).trans start.width,n,
        (xl 9 (by decide) (by decide) (by decide) (by decide)).trans start.left,
        (xl 10 (by decide) (by decide) (by decide) (by decide)).trans start.source,
        (xl 11 (by decide) (by decide) (by decide) (by decide)).trans start.dest,
        (xl 5 (by decide) (by decide) (by decide) (by decide)).trans start.tmp,
        fun i hi => (congrFun gfields _).trans (start.acc i hi),
        fun i hi => (congrFun gfields _).trans (inputs.1 i hi)⟩
      change v.pc+1+1+1=13;rw [vp]
    obtain ⟨d,out⟩ := iteration_run productTape I (t+7) 13 m (b.natDegree+1)
      (2*w) ptr (4*w) (6*w) a b iteration_loc (xTime.symm ▸ atX) width (by omega)
      (by omega) (by omega) (by omega)
    let y := FieldRAM.run productCode I (t+7+d)
    let z : State F := {y with pc:=6}
    have op : y.pc=56 := out.pc
    have oy : y.status=.running := out.live
    have pick : productTape[56]?=some (det (.jump 6)) := rfl
    have jump : DetPath productTape y z 1 := DetPath.one (op.symm ▸ pick) (by simp [FieldRAM.step,oy,op,det_fetch pick,z])
    have zTime : FieldRAM.run productCode I ((t+7+d)+1)=z := advance_path I jump rfl
    have newWidth : m+(b.natDegree+1)-1=m+b.natDegree := by omega
    have atZ : AtGuard z w (m+b.natDegree) (ptr+(b.natDegree+1)) (a*b) :=
      ⟨rfl,oy,newWidth ▸ out.leftWidth,out.leftBase,out.rightBase,out.outputBase,out.scratch,newWidth ▸ out.computed⟩
    have tailInputs : BlocksAt z.fields (ptr+(b.natDegree+1)) bs := by
      apply blocks_frame _ (2*w) _ _ (by omega) inputs.2
      intro i hi
      have hit := out.before i hi
      rw [xRaw] at hit
      exact hit.trans (congrFun gfields _)
    have tailSizes (i : Fin bs.length) : (initial I).naturals (402+((k+1)+i.val))=(bs.get i).natDegree+1 := by
      simpa [Nat.add_assoc,Nat.add_comm 1 i.val] using sizes i.succ
    have deg : (a*b).natDegree < m+b.natDegree := (Polynomial.natDegree_mul_le ..).trans_lt (by omega)
    have next := ih ((t+7+d)+1) (m+b.natDegree) (ptr+(b.natDegree+1)) (k+1) (a*b)
      (zTime.symm ▸ atZ) (by omega) (by simp at count;omega) tailSizes (zTime.symm ▸ tailInputs)
      deg (by omega) (by omega)
    obtain ⟨d',hEnd,hOps,hSpace⟩ := next
    refine ⟨7+d+1+d',?_⟩
    rw [show t+(7+d+1+d')=((t+7+d)+1)+d' by omega]
    change AtOut _ w (m+(b.natDegree+degSum bs)) (a*(b*bs.prod)) ∧ _ ∧ _
    refine ⟨by simpa only [Nat.add_assoc,mul_assoc] using hEnd,?_,?_⟩
    · rw [zTime] at hOps
      have cost := out.ops
      rw [xRaw] at cost
      change z.fieldOps=s.fieldOps+2*(b.natDegree+1)*m at cost
      change (FieldRAM.run productCode I _).fieldOps≤s.fieldOps+2*w*((b.natDegree+1)+widthSum bs)
      rw [cost] at hOps
      apply hOps.trans
      have bound := Nat.mul_le_mul_right (2*(b.natDegree+1)) (show m≤w by omega)
      nlinarith
    · rw [zTime] at hSpace
      have space := out.space
      rw [xRaw] at space
      change z.fieldSpace≤max s.fieldSpace (6*w+1) at space
      exact hSpace.trans (max_le space (le_max_right _ _))


/-- The public workspace contains the source coefficients first. The upper bound
on their total width keeps the accumulator initialization outside that input. -/
theorem product_run {F : Type*} [Field F] (I : FieldRAM.Input F) (bs : List F[X]) (w : ℕ)
    (bound : (initial I).naturals 401=w) (header : (initial I).naturals 400=bs.length)
    (sizes : ∀ i : Fin bs.length, (initial I).naturals (402+i.val)=(bs.get i).natDegree+1)
    (inputs : BlocksAt (initial I).fields 0 bs)
    (sum : degSum bs+1≤w) (fits : widthSum bs≤2*w) :
    ∃ fuel ops space out, FieldRAM.Executes productCode I out fuel ops space ∧
      out.naturals=[] ∧ out.fields=List.ofFn (fun i : Fin (degSum bs+1) => bs.prod.coeff i) ∧
      ops≤2*w*widthSum bs ∧ space≤max I.fields.length (6*w+1) := by
  let s := initial I
  let u := controlState init s
  let v := nextField u (2*w) (1:F) [] 0
  have ini : FieldRAM.run productCode I 0=s := by rw [FieldRAM.run]
  have initPath := control_run productTape 0 init s init_loc rfl rfl
  have up : u.pc=5 := rfl
  have uw : u.naturals 9=2*w := by
    have b : s.naturals 401=w := bound
    simp [u,init,controlState,NatCommand.apply,NatCommand.effect,b,two_mul]
  have chosen : productTape[5]?=some (det (.fieldConst 9 1)) := rfl
  have boot : DetPath productTape u v 1 := DetPath.one (up.symm ▸ chosen)
    (by simp [FieldRAM.step,show u.status=.running from rfl,up,det_fetch chosen,uw,v])
  have vtime : FieldRAM.run productCode I 6=v := advance_path I (initPath.trans boot) ini
  have start : AtGuard v w 1 0 (1:F[X]) := by
    refine ⟨rfl,rfl,rfl,uw,rfl,?_,?_,?_⟩
    · change (s.naturals 401+s.naturals 401)+(s.naturals 401+s.naturals 401)=4*w
      have b : s.naturals 401=w := bound
      rw [b];omega
    · change ((s.naturals 401+s.naturals 401)+(s.naturals 401+s.naturals 401))+
        (s.naturals 401+s.naturals 401)=6*w
      have b : s.naturals 401=w := bound
      rw [b];omega
    · intro i hi
      have : i=0 := by omega
      subst i
      simp [v,nextField,touch]
  have inputV : BlocksAt v.fields 0 bs := by
    apply blocks_frame _ (2*w) _ _ (by omega) inputs
    intro i hi
    change Function.update u.fields (2*w) (1:F) i=_
    exact Function.update_of_ne (by omega) _ _
  obtain ⟨d,atOut,oc,sc⟩ := sweep I bs 6 w 1 0 0 bs.length (1:F[X]) (vtime.symm ▸ start)
    (by omega) (by omega) header (by simpa) (vtime.symm ▸ inputV)
    (by simp) (by omega) (by omega)
  let z := FieldRAM.run productCode I (6+d)
  have h : AtOut z w (degSum bs+1) bs.prod := by simpa only [one_mul,Nat.add_comm 1] using atOut
  let x := controlState outputPorts z
  have xp := control_run productTape 57 outputPorts z output_loc h.pc h.live
  have xAt : MoveAt x 62 (2*w) 0 (degSum bs+1) := by
    refine ⟨?_,h.live,?_,?_,?_,?_,?_⟩ <;>
      simp [x,outputPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
        moveSrc,moveDst,moveCount,ctlZero,ctlOne,h.left,h.width,h.pc]
  obtain ⟨y,copy,yAt,natFrame,co,cs,elems,_⟩ := move_run productTape _ _ _ _ x move_loc xAt
    (Or.inr (by omega))
  let b := controlState outputLengths y
  have yp := control_run productTape 68 outputLengths y sizes_loc yAt.pc yAt.running
  have yW : y.naturals 8=degSum bs+1 :=
    (natFrame 8 (by decide) (by decide) (by decide)).trans h.width
  have bN : b.naturals 0=0 := rfl
  have bW : b.naturals 1=degSum bs+1 := by
    simp [b,outputLengths,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,yW,yAt.zero]
  let done : State F := {b with status:=.done,fieldSpace:=max b.fieldSpace (b.naturals 1)}
  have bp : b.pc=70 := by change y.pc+1+1=70;rw [yAt.pc]
  have endOp : productTape[70]?=some (det .halt) := rfl
  have halt : DetPath productTape b done 1 := DetPath.one (bp.symm ▸ endOp)
    (by simp [FieldRAM.step,show b.status=.running from yAt.running,bp,det_fetch endOp,done])
  let fuel := 6+d+(5+((6*(degSum bs+1)+1)+(2+1)))
  have endpoint : FieldRAM.run productCode I fuel=done :=
    advance_path I (xp.trans (copy.trans (yp.trans halt))) rfl
  have ops : z.fieldOps ≤ 2*w*widthSum bs := by
    rw [vtime] at oc
    exact (Nat.zero_add _).subst oc
  have space : z.fieldSpace≤max I.fields.length (6*w+1) := by
    rw [vtime] at sc
    change z.fieldSpace≤max (max I.fields.length (2*w+1)) (6*w+1) at sc
    omega
  refine ⟨fuel,done.fieldOps,done.fieldSpace,FieldRAM.readOutput done,?_,?_,?_,?_,?_⟩
  · unfold FieldRAM.Executes
    rw [endpoint]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · change List.ofFn (fun i : Fin (b.naturals 0) => b.naturals (i.val+2))=[]
    exact List.length_eq_zero_iff.mp (by simp [bN])
  · apply List.ext_getElem
    · change (List.ofFn (fun i : Fin (b.naturals 1) => b.fields i.val)).length=_
      simp [bW]
    · intro j hj hfind
      have hj' : j<degSum bs+1 := by simpa using hfind
      change (List.ofFn (fun i : Fin (b.naturals 1) => b.fields i.val))[j]=_
      simp only [List.getElem_ofFn]
      have eq := elems j hj'
      change y.fields j=bs.prod.coeff j
      simpa using eq.trans (h.acc j hj')
  · change y.fieldOps≤_
    exact co ▸ ops
  · change max y.fieldSpace (b.naturals 1)≤_
    rw [bW]
    change y.fieldSpace≤max z.fieldSpace (max (2*w+(degSum bs+1)) (0+(degSum bs+1))) at cs
    omega

end ANTLocal.Ch20.Berlekamp.RadicalProduct
end
