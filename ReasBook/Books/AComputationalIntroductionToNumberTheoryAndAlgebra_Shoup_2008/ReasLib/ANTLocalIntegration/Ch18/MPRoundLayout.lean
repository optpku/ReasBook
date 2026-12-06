/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundPath
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EDFOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarCall
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal

/-- Every instance has the same program. The slot span is computed from
the original input dimensions even when the actual degree bound is truncated. -/
def span (ell M : ℕ) := 32*(2*M*ell+1)
def matrixAddr (ell M : ℕ) := 2*span ell M+1
def polyAddr (ell M : ℕ) := 4*span ell M+1
def filterAddr (ell M : ℕ) := 6*span ell M+1
def capacity (ell M : ℕ) := 24*span ell M

def setupControls : List NatCommand :=
  [.constant 193 0,.constant 195 1,.constant 197 2,
   .add 151 0 193,.add 153 1 193,.sub 157 153 151,.sub 155 153 157,
   .mul 187 153 151,.mul 187 187 197,.add 157 187 195,.constant 189 32,.mul 157 157 189,
   .mul 163 157 197,.add 163 163 195,.constant 159 0]

structure fixed (s : State F) (ell M : ℕ) : Prop where
  columns : s.naturals 151=ell
  original : s.naturals 153=M
  bound : s.naturals 155=min M ell
  size : s.naturals 157=span ell M
  matrix : s.naturals 163=matrixAddr ell M
  full : s.naturals 187=2*M*ell
  zero : s.naturals 193=0
  one : s.naturals 195=1
  two : s.naturals 197=2

theorem fixed.frame {s y : State F} {ell M : ℕ} (h : fixed s ell M)
    (eqn : ∀ j, 151≤j → y.naturals j=s.naturals j) : fixed y ell M :=
  ⟨(eqn _ (by decide)).trans h.columns,(eqn _ (by decide)).trans h.original,
   (eqn _ (by decide)).trans h.bound,(eqn _ (by decide)).trans h.size,
   (eqn _ (by decide)).trans h.matrix,(eqn _ (by decide)).trans h.full,
   (eqn _ (by decide)).trans h.zero,(eqn _ (by decide)).trans h.one,(eqn _ (by decide)).trans h.two⟩

theorem setup_controls (s : State F) {ell M : ℕ} (a : s.naturals 0=ell) (b : s.naturals 1=M) :
    let y:=controlState setupControls s
    fixed y ell M ∧ y.naturals 159=0 := by
  dsimp only
  have trunc : M-(M-ell)=min M ell := by omega
  have pow : M*ell*2=2*M*ell := by ring
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [setupControls,controlState,NatCommand.apply,NatCommand.effect,span,matrixAddr,a,b,trunc,pow,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

/-- Natural controls used by the generic array loop. Distinct copies may
read the same (odd) archive and fill increasing or descending windows. -/
def arrayHeader (source dest count u v : ℕ) : List NatCommand :=
  [.add 91 source 193,.add 93 dest 193,.add 90 count 193,.constant 92 u,.constant 94 v,
   .constant 95 1,.constant 96 0]

def archiveHead : List NatCommand :=
  [.constant 97 0,.mul 98 155 197,.mul 98 98 151] ++ arrayHeader 97 163 98 1 2

def bootCode : Program :=
  controlCode setupControls ++ (controlCode archiveHead ++ deterministic (MPArray.code .copy false false 25 31))

private theorem archive_header {F : Type*} (s : State F) {ell M : ℕ} (r : fixed s ell M)
    (pc : s.pc=15) (live : s.status=.running) :
    let z:=controlState archiveHead s
    MPArray.At z 25 0 (matrixAddr ell M) 1 2 (2*min M ell*ell) ∧ fixed z ell M ∧
    z.naturals 159=s.naturals 159 := by
  have eq : min M ell*2*ell=2*min M ell*ell := by ring
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try first | rfl | (simp [archiveHead,arrayHeader,controlState,NatCommand.apply,NatCommand.effect,pc,live,
    r.columns,r.bound,r.two,r.matrix,r.zero,eq]; done)
  apply r.frame
  intro j hj
  simp [archiveHead,arrayHeader,controlState,NatCommand.apply,NatCommand.effect,
    Function.update_of_ne (show j≠97 by omega),Function.update_of_ne (show j≠98 by omega),
    Function.update_of_ne (show j≠91 by omega),Function.update_of_ne (show j≠93 by omega),
    Function.update_of_ne (show j≠90 by omega),Function.update_of_ne (show j≠92 by omega),
    Function.update_of_ne (show j≠94 by omega),Function.update_of_ne (show j≠95 by omega),
    Function.update_of_ne (show j≠96 by omega)]

def bookInput {F : Type*} [Fintype F] (ell M : ℕ) (seq : ℕ → Fin ell → F) : FieldRAM.Input F :=
  ⟨[ell,M,Fintype.card F],(List.ofFn fun i : Fin (2*M) ↦ List.ofFn (seq i.val)).flatten⟩

theorem input_length {F : Type*} [Fintype F] (ell M : ℕ) (seq : ℕ → Fin ell → F) :
    (bookInput ell M seq).fields.length=2*M*ell := by
  simp [bookInput,List.length_flatten,Function.comp_def,List.ofFn_const]

theorem flat_entry {F : Type*} [Field F] [Fintype F] (ell M : ℕ) (seq : ℕ → Fin ell → F)
    {i : ℕ} (hi : i<2*M) (j : Fin ell) :
    (FieldRAM.initial (bookInput ell M seq)).fields (i*ell+j.val)=seq i j := by
  have aux (r : ℕ) (f : Fin r → Fin ell → F) (a : Fin r) :
      ((List.ofFn fun k ↦ List.ofFn (f k)).flatten)[a.val*ell+j.val]?=some (f a j) := by
    induction r with
    | zero => exact Fin.elim0 a
    | succ r ih =>
      rw [List.ofFn_succ,List.flatten_cons]
      refine Fin.cases ?_ (fun k ↦ ?_) a
      · simp [List.getElem?_append_left, j.isLt]
      · have idx : (k.succ.val*ell+j.val)=(List.ofFn (f 0)).length+(k.val*ell+j.val) := by
          simp [Fin.val_succ,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm]
        rw [idx,List.getElem?_append_right (by omega)]
        simpa using ih (fun t ↦ f t.succ) k
  have get:=aux (2*M) (fun k ↦ seq k.val) ⟨i,hi⟩
  exact congrArg (fun v : Option F ↦ v.getD 0) get

/-- The first 2 min(M,ell) rows suffice for all later rounds; the positions
on the publicly supplied tape still use its actual original dimensions. -/
def matrixSaved {F : Type*} (s : State F) (ell M : ℕ) (seq : ℕ → Fin ell → F) : Prop :=
  ∀ i<2*min M ell, ∀ j : Fin ell, s.fields (matrixAddr ell M+2*(i*ell+j.val))=seq i j

def polySaved {F : Type*} [Field F] (s : State F) (ell M : ℕ) (g : F[X]) : Prop :=
  ∀ i≤g.natDegree, s.fields (polyAddr ell M+2*i)=g.coeff i

theorem prefix_le (ell M : ℕ) : 2*min M ell*ell ≤ 2*M*ell :=
  Nat.mul_le_mul_right ell (Nat.mul_le_mul_left 2 (min_le_left ..))

theorem row_bound {r ell i j : ℕ} (hi : i<r) (hj : j<ell) : i*ell+j<r*ell := by
  have le := Nat.mul_le_mul_right ell (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at le; omega

theorem boot_run {F : Type*} [Field F] [Fintype F] (P : Program) (ell M : ℕ) (seq : ℕ → Fin ell → F)
    (loc : Placed P 0 bootCode) :
    ∃ n s, DetPath P (FieldRAM.initial (bookInput ell M seq)) s n ∧ s.pc=31 ∧ s.status=.running ∧
      fixed s ell M ∧ s.naturals 159=0 ∧ matrixSaved s ell M seq ∧
      s.fieldOps=0 ∧ s.fieldSpace≤capacity ell M := by
  let I:=bookInput ell M seq
  let inp:=FieldRAM.initial I
  let a:=controlState setupControls inp
  let b:=controlState archiveHead a
  obtain ⟨first,next⟩ := placed_append loc
  obtain ⟨second,third⟩ := placed_append next
  have start := control_run P 0 setupControls inp first rfl rfl
  obtain ⟨fix,degree⟩ := setup_controls inp (ell:=ell) (M:=M) rfl rfl
  have head := control_run P 15 archiveHead a second rfl rfl
  obtain ⟨cursor,fixed',dg⟩ := archive_header a fix rfl rfl
  let Q:=matrixAddr ell M
  let len:=2*min M ell*ell
  let room:=capacity ell M
  have lenMax : len≤2*M*ell := prefix_le ell M
  have S1 : span ell M=32*(2*M*ell+1) := rfl
  have spl : b.fieldSpace=2*M*ell := by
    exact input_length ell M seq
  have port : MPArray.placed (RandomFieldRAM.deterministicCode P) .copy false false 25 31 :=
    placed_code third
  let finish := (FieldRAM.step (RandomFieldRAM.deterministicCode P))^[6*len+1] b
  have enough : b.fieldSpace≤room := by rw [spl]; dsimp [room,capacity]; omega
  have ran := MPArray.array_run (RandomFieldRAM.deterministicCode P) .copy false false 25 31 b
    (fun i ↦ i) (fun i ↦ Q+2*i) 1 2 len room port cursor enough
    (fun i hi ↦ by dsimp [Q,room,capacity,matrixAddr]; omega)
    (fun i _ ↦ by simp [MPArray.shift])
    (fun i _ ↦ by simp [MPArray.shift]; omega)
    (fun _ i hi j hj ↦ by dsimp [Q,matrixAddr]; omega)
    (fun i _ j _ h ↦ by omega)
  obtain ⟨pc,lv,copied,_,nats,cost,cap⟩ := ran
  have route :=  path_of_running P b (6*len+1) lv
  refine ⟨_,finish,start.trans (head.trans route),pc,lv,fixed'.frame (fun j hj ↦ nats j (by omega) (by omega) (by omega)),
    (nats 159 (by decide) (by decide) (by decide)).trans (dg.trans degree),?_,cost,cap⟩
  intro i hi j
  have packed := copied (i*ell+j.val) (row_bound hi j.isLt)
  have src : b.fields (i*ell+j.val)=seq i j :=
    flat_entry ell M seq (by have := Nat.mul_le_mul_left 2 (min_le_left M ell); omega) j
  exact packed.trans src

end ANTLocal.Ch18.MPReal
