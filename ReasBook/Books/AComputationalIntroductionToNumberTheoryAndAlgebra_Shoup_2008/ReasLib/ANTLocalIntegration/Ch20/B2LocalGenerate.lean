/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2LocalGenerateLoop

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.LocalGenerate
open Polynomial ANTLocal.Computation EDFMachine Machine

def copyPorts : List NatCommand := [.copy moveSrc bankReg,.constant moveDst 0,.copy moveCount ellReg]
def outputPorts : List NatCommand := [.copy 1 ellReg,.constant 0 0]
/-- Accumulate above the dense input and move the padded result to the output cells.
The copy, including the all-zero output at rank zero, uses no field operations. -/
def tape : Program :=
  controlCode boot ++ (loopTape boot.length ++
    (controlCode copyPorts ++ (deterministic (moveCode (boot.length+25)) ++
      (controlCode outputPorts ++ [det .halt]))))
def program : FieldRAM.Program := RandomFieldRAM.deterministicCode tape

private theorem initial_coeff {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (ell : ℕ) (g : Fin r → F[X]) (c : Fin r → F) (i : Fin r) (j : ℕ) (hj : j<rowWidth g i) :
    (FieldRAM.initial (input ell g c)).fields (r+rowOffset g 0 i+j)=(g i).coeff j := by
  change ((List.ofFn c ++ basisFields g)[r+rowOffset g 0 i+j]?).getD 0=_
  rw [List.getElem?_append_right (by simp;omega),List.length_ofFn,
    show r+rowOffset g 0 i+j-r=rowOffset g 0 i+j by omega]
  have old := initial_basis_coeff (0 : F[X]) g i j hj
  change ((polynomialCoefficients (0:F[X]) ++ basisFields g)[rowOffset g ((0:F[X]).natDegree+1) i+j]?).getD 0=_ at old
  have len : (polynomialCoefficients (0:F[X])).length=1 := by simp [polynomialCoefficients]
  have off : rowOffset g ((0:F[X]).natDegree+1) i=1+rowOffset g 0 i := by simp [rowOffset]
  rw [off,List.getElem?_append_right (by rw [len]; omega),len] at old
  rw [show 1+rowOffset g 0 i+j-1=rowOffset g 0 i+j by omega] at old
  exact old

private theorem initial_ready {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (ell : ℕ) (g : Fin r → F[X]) (c : Fin r → F) (pos : 0<ell)
    (widths : ∀ k : Fin r,(g k).natDegree+1≤ell) :
    LoopAt ell g c (controlState boot (FieldRAM.initial (input ell g c))) boot.length 0 := by
  let s := FieldRAM.initial (input ell g c)
  let m := controlState boot s
  obtain ⟨layout,ix,coef,src⟩ := boot_ok ell g c pos
  have frame := controlledState_frame boot s
  refine ⟨by simpa [s,FieldRAM.initial] using frame.1,frame.2.1,layout,ix,?_,coef,?_,?_,?_⟩
  · simpa [rowOffset] using src
  · intro k
    rw [frame.2.2.1]
    change ((List.ofFn c ++ basisFields g)[k.val]?).getD 0=_
    simp [List.getElem?_append_left,List.getElem?_ofFn,k.isLt]
  · intro k j hj
    rw [frame.2.2.1]
    exact initial_coeff ell g c k j hj
  · intro j hj
    rw [frame.2.2.1,partialSample_zero,Polynomial.coeff_zero]
    change ((List.ofFn c ++ basisFields g)[bank r ell+j]?).getD 0=0
    have bound := source_end_bound ell g widths
    rw [List.getElem?_eq_none (by simp [basisFields_length,bank];omega)]
    rfl

private theorem decode {F : Type*} [Field F] {r : ℕ} (ell : ℕ) (g : Fin r → F[X]) (c : Fin r → F)
    (widths : ∀ k : Fin r,(g k).natDegree+1≤ell) :
    polynomialOfList (List.ofFn (fun j : Fin ell => (samplePolynomial g c).coeff j.val))=samplePolynomial g c := by
  ext j
  rw [polynomialOfList,finsetSum_coeff]
  simp only [List.length_ofFn,coeff_monomial]
  by_cases hj : j<ell
  · rw [Finset.sum_eq_single j]
    · simp [List.getElem?_ofFn,hj]
    · intro i _ hi; simp [hi,ne_comm]
    · simp [hj]
  · rw [Finset.sum_eq_zero]
    · symm
      rw [samplePolynomial,finsetSum_coeff]
      exact Finset.sum_eq_zero fun k _ => by
        rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by have := widths k;omega),mul_zero]
    · intro i hi
      have ne : i≠j := by have := Finset.mem_range.mp hi;omega
      simp [ne,ne_comm]

private theorem run_after {F : Type*} [Field F] {P : Program}
    {s z : State F} {n : ℕ} (path : DetPath P s z n)
    (x : FieldRAM.Input F) (t : ℕ) (hs : FieldRAM.run (RandomFieldRAM.deterministicCode P) x t=s) :
    FieldRAM.run (RandomFieldRAM.deterministicCode P) x (t+n)=z := by
  induction path generalizing t with
  | nil => simpa using hs
  | cons fetch tick p ih =>
    have more := ih (t+1) (by rw [FieldRAM.run,hs,tick])
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using more

attribute [local irreducible] boot

private theorem sites :
    Placed tape 0 (controlCode boot) ∧ Placed tape boot.length (loopTape boot.length) ∧
    Placed tape (boot.length+22) (controlCode copyPorts) ∧
    Placed tape (boot.length+25) (deterministic (moveCode (boot.length+25))) ∧
    Placed tape (boot.length+31) (controlCode outputPorts) ∧ tape[boot.length+33]?=some (det .halt) := by
  have all : Placed tape 0 tape := by intro i hi;simp
  unfold tape at all
  obtain ⟨a,t⟩ := placed_append all
  obtain ⟨b,t⟩ := placed_append t
  obtain ⟨c,t⟩ := placed_append t
  obtain ⟨d,t⟩ := placed_append t
  obtain ⟨e,l⟩ := placed_append t
  have bl : (controlCode boot).length=boot.length := by simp [controlCode]
  have ll : (loopTape boot.length).length=22 := rfl
  simp only [bl,ll,Nat.zero_add] at b c d e l
  exact ⟨a,b,c,d,e,l 0 (by decide)⟩

set_option maxRecDepth 4096 in
theorem correct {F : Type*} [Field F] [Fintype F] (r ell : ℕ) (g : Fin r → F[X]) (c : Fin r → F)
    (pos : 0<ell) (widths : ∀ k,(g k).natDegree+1≤ell) :
    ∃ out : FieldRAM.Output F, polynomialOutput out (samplePolynomial g c) ∧
      ANTLocal.Ch17.Fast.OperationsWithin program (input ell g c) out (2*r*ell) := by
  let x := input ell g c
  let s := FieldRAM.initial x
  let b := controlState boot s
  obtain ⟨bootAt,loopAt,copyAt,moveAt,endAt,haltAt⟩ := sites
  have booted : DetPath tape s b boot.length := control_run tape 0 boot s bootAt rfl rfl
  obtain ⟨z,t,path,ready,ops⟩ := loop_run ell g c tape boot.length 0 r b loopAt
    (initial_ready ell g c pos widths) (by omega) pos widths
  let m := controlState copyPorts z
  have setPorts : DetPath tape z m 3 := control_run tape _ _ _ copyAt ready.pc ready.live
  have start : MoveAt m (boot.length+25) (bank r ell) 0 ell := by
    refine ⟨?_,ready.live,?_,?_,?_,?_,?_⟩
    · rw [(controlledState_frame copyPorts z).1,ready.pc];rfl
    all_goals simp [m,copyPorts,controlState,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      ready.layout.zero,ready.layout.one,ready.layout.width,ready.layout.base]
  obtain ⟨v,move,finish,keep,mOps,_,written,_⟩ := move_run tape _ (bank r ell) 0 ell m moveAt start
    (.inr (by dsimp [bank];omega))
  have size : v.naturals ellReg=ell := (keep _ (by decide) (by decide) (by decide)).trans ready.layout.width
  let h := controlState outputPorts v
  have output : DetPath tape v h 2 := control_run tape _ _ _ endAt finish.pc finish.running
  let fin : State F := {h with status:=.done, fieldSpace:= max h.fieldSpace (h.naturals 1)}
  have pc : h.pc=boot.length+33 := by rw [(controlledState_frame outputPorts v).1,finish.pc];rfl
  have halt : DetPath tape h fin 1 := by
    have atPC : tape[h.pc]?=some (det .halt) := pc.symm ▸ haltAt
    apply DetPath.one atPC
    have live : h.status=.running := finish.running
    simp [FieldRAM.step,live,det_fetch atPC,fin]
  have trail := booted.trans (path.trans (setPorts.trans (move.trans (output.trans halt))))
  have ran := run_after trail x 0 rfl
  simp only [Nat.zero_add] at ran
  let out := FieldRAM.readOutput fin
  have lens : fin.naturals 0=0 ∧ fin.naturals 1=ell := by
    simp [fin,h,outputPorts,controlState,NatCommand.apply,NatCommand.copy,NatCommand.effect,size,finish.zero]
  have coeffs (j : ℕ) (hj : j<ell) : fin.fields j=(samplePolynomial g c).coeff j := by
    have vv := written j hj
    simp only [Nat.zero_add] at vv
    change v.fields j=_
    rw [vv]
    exact (ready.sum j hj).trans (congrArg (fun p : F[X] => p.coeff j) (partialSample_final g c))
  have form : polynomialOutput out (samplePolynomial g c) := by
    refine ⟨by simp [out,FieldRAM.readOutput,lens],?_⟩
    change polynomialOfList (List.ofFn (fun i : Fin (fin.naturals 1) => fin.fields i.val))=_
    convert decode ell g c widths using 2
    apply List.ext_getElem
    · simp [lens]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn]
      exact coeffs i (by simpa using h₂)
  have total : fin.fieldOps=2*rowOffset g 0 r := by
    change v.fieldOps=_
    rw [mOps]
    change z.fieldOps=_
    rw [ops]
    have startOps := (controlledState_frame boot s).2.2.2.1
    change b.fieldOps=0 at startOps
    rw [startOps]
    simp [rowOffset]
  refine ⟨out,form,boot.length+(t+(3+(6*ell+1+(2+1)))),2*rowOffset g 0 r,fin.fieldSpace,?_,?_⟩
  · change FieldRAM.Executes program x out _ _ _
    unfold FieldRAM.Executes program
    rw [ran]
    exact ⟨rfl,rfl,total,rfl⟩
  · exact_mod_cast (show 2*rowOffset g 0 r ≤ 2*r*ell by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (source_end_bound ell g widths))
end ANTLocal.Ch20.Berlekamp.LocalGenerate
