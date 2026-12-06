/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Merged
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Algorithm_20_6_2

@[expose] public section
namespace ANTLocal.Ch20.B2Machine

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine (controlTape controls_on_run bufferTape buffer_on_run ddf_fetch)
open ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.DistinctDegree.Quotient

/-- A low-degree current factor and the unchanged sample from the global round. -/
structure BlockInput {F : Type*} [Field F] (s : State F) (entry D e q : ℕ)
    (g v : F[X]) : Prop where
  pc : s.pc = entry
  live : s.status = .running
  degreeReg : s.naturals 120 = e
  sampleBase : s.naturals 133 = 80*(D+1)
  sampleWidth : s.naturals 134 = D
  card : s.naturals 135 = q
  log : s.naturals 136 = Nat.log 2 q
  parity : s.naturals 137 = q%2
  modulus : ∀ i < e+1, s.fields i = g.coeff i
  sample : ∀ i < D, s.fields (80*(D+1)+i) = v.coeff i
  sampleExtent : 80*(D+1)+D ≤ s.fieldSpace
  zero : ∀ i, 2*e+1 ≤ i → i < 9*e+3 → s.fields i = 0

def reductionSeed : List Assignment :=
  [.const 62 0,.const 63 1,.add 126 134 63,.const 125 12,.mul 126 126 125,
    .add 127 126 134,.add 67 126 62,.add 68 133 62,.add 69 134 62]

def reductionPorts : List Assignment :=
  [.add 8 120 62,.const 9 0,.add 10 126 62,.add 11 134 62,.add 12 127 62]

def remainderTransfer : List Assignment :=
  [.add 67 120 63,.add 68 126 62,.add 69 120 62]

def blockReductionCode (entry : ℕ) : Program :=
  controlTape reductionSeed ++ bufferTape (entry+9) true ++ controlTape reductionPorts ++
    quotientCode (entry+20) (entry+38) ++ controlTape remainderTransfer ++ bufferTape (entry+41) true

theorem blockReductionCode_length (entry : ℕ) : (blockReductionCode entry).length = 47 := rfl

def blockReductionFuel (D e : ℕ) : ℕ :=
  9+(6*D+1)+5+quotientFuel e D+3+(6*e+1)

/-- The reduction used by either splitter. It preserves the modulus, the global
sample, and all local zero banks outside the remainder window. -/
structure ReductionResult {F : Type*} [Field F] (s z : State F) (entry D e : ℕ)
    (g v : F[X]) : Prop where
  pc : z.pc = entry+47
  live : z.status = .running
  modulus : ∀ i < e+1, z.fields i = g.coeff i
  residue : ∀ i < e, z.fields (e+1+i) = (v %ₘ g).coeff i
  zero : ∀ i, 2*e+1 ≤ i → i < 9*e+3 → z.fields i = 0
  ops : z.fieldOps = s.fieldOps+2*e*(D-e)
  space : z.fieldSpace ≤ max s.fieldSpace (32*(D+1))
  naturals : ∀ j, 132 ≤ j → z.naturals j = s.naturals j
  degreeReg : z.naturals 120 = e
  frame : ∀ j, 32*(D+1) ≤ j → z.fields j = s.fields j

attribute [local irreducible] run

set_option maxHeartbeats 1600000 in
theorem blockReduction_correct {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (t entry D e q : ℕ) (g v : F[X])
    (fetch : ∀ i < 47, code[entry+i]? = (blockReductionCode entry)[i]?)
    (ready : BlockInput (run code input t) entry D e q g v)
    (ep : 0 < e) (le : e ≤ D) (gm : g.Monic) (gd : g.natDegree = e)
    (vd : v.degree < (D : ℕ)) :
    ReductionResult (run code input t) (run code input (t+blockReductionFuel D e)) entry D e g v := by
  let s := run code input t
  let a := controlTape reductionSeed
  let b := bufferTape (entry+9) true
  let c := controlTape reductionPorts
  let d := quotientCode (entry+20) (entry+38)
  let p := controlTape remainderTransfer
  let m := bufferTape (entry+41) true
  let U := 12*(D+1)
  let S := U+D
  let W := max s.fieldSpace (32*(D+1))
  have hf : ∀ i < (a++b++c++d++p++m).length, code[entry+i]? = (a++b++c++d++p++m)[i]? := by
    change ∀ i < (blockReductionCode entry).length, _
    rwa [blockReductionCode_length]
  have fa : ∀ i < 9, code[entry+i]? = a[i]? := by
    simpa only [List.nil_append,List.length_nil,Nat.add_zero,List.append_assoc,show a.length=9 from rfl] using
      (ddf_fetch code [] a (b++c++d++p++m) entry (by simpa only [List.nil_append,List.append_assoc] using hf))
  have fb : ∀ i < 6, code[entry+9+i]? = b[i]? := by
    simpa only [show a.length=9 from rfl,show b.length=6 from rfl] using (ddf_fetch code a b (c++d++p++m) entry
      (by simpa only [List.append_assoc] using hf))
  have fc : ∀ i < 5, code[entry+15+i]? = c[i]? := by
    simpa only [show (a++b).length=15 from rfl,show c.length=5 from rfl] using (ddf_fetch code (a++b) c (d++p++m) entry
      (by simpa only [List.append_assoc] using hf))
  have fd : ∀ i < 18, code[entry+20+i]? = d[i]? := by
    simpa only [show (a++b++c).length=20 from rfl,show d.length=18 from rfl] using
      (ddf_fetch code (a++b++c) d (p++m) entry (by simpa only [List.append_assoc] using hf))
  have fp : ∀ i < 3, code[entry+38+i]? = p[i]? := by
    simpa only [show (a++b++c++d).length=38 from rfl,show p.length=3 from rfl] using
      (ddf_fetch code (a++b++c++d) p m entry (by simpa only [List.append_assoc] using hf))
  have fm : ∀ i < 6, code[entry+41+i]? = m[i]? := by
    simpa only [show (a++b++c++d++p).length=41 from rfl,show m.length=6 from rfl,List.append_nil] using
      (ddf_fetch code (a++b++c++d++p) m [] entry (by simpa only [List.append_nil] using hf))
  let t1 := t+9
  let t2 := t1+(6*D+1)
  let t3 := t2+5
  let t4 := t3+quotientFuel e D
  let t5 := t4+3
  let t6 := t5+(6*e+1)
  let x1 := run code input t1
  let x2 := run code input t2
  let x3 := run code input t3
  let x4 := run code input t4
  let x5 := run code input t5
  let x6 := run code input t6
  have at1 : x1 = afterControls s reductionSeed :=
    controls_on_run code input t entry reductionSeed fa ready.pc ready.live
  have cx1 : x1.pc = entry+9 := by rw [at1]; exact (afterControls_frame s reductionSeed).1.trans (by rw [ready.pc]; rfl)
  have live1 : x1.status = .running := by rw [at1]; exact (afterControls_frame s reductionSeed).2.1.trans ready.live
  have keep1 (r : ℕ) (h : r = 120 ∨ 132 ≤ r) : x1.naturals r = s.naturals r := by
    rw [at1]
    apply ANTLocal.Ch20.EDFMachine.afterControls_preserves
    simp [reductionSeed,ANTLocal.Ch20.EDFMachine.assignmentDestination]
    omega
  have source1 : s.naturals 133 = 80*(D+1) := ready.sampleBase
  have width1 : s.naturals 134 = D := ready.sampleWidth
  have u1 : x1.naturals 126 = U := by
    rw [at1]
    simp [U,afterControls,reductionSeed,Assignment.apply,nextNat,width1,Nat.mul_comm]
  have S1 : x1.naturals 127 = S := by
    rw [at1]
    simp [S,U,afterControls,reductionSeed,Assignment.apply,nextNat,width1,Nat.mul_comm]
  have ent : BufferEntry x1 (entry+9) U (80*(D+1)) D := by
    refine ⟨cx1,live1,?_,?_,?_,?_,?_⟩ <;>
      rw [at1] <;> simp [U,afterControls,reductionSeed,Assignment.apply,nextNat,
        width1,source1,Nat.mul_comm]
  have xa := buffer_on_run code input t1 (entry+9) U (80*(D+1)) D true fb ent (fun _ => Or.inl (by try dsimp [U]; omega))
  have at3 : x3 = afterControls x2 reductionPorts :=
    controls_on_run code input t2 (entry+15) reductionPorts fc xa.pc xa.live
  have prop2 (j : ℕ) (h67 : j ≠ 67) (h68 : j ≠ 68) (h69 : j ≠ 69)
      (h : j = 120 ∨ 132 ≤ j) : x2.naturals j = s.naturals j :=
    (xa.registers _ h67 h68 h69).trans (keep1 _ h)
  have u2 : x2.naturals 126 = U := (xa.registers 126 (by decide) (by decide) (by decide)).trans u1
  have S2 : x2.naturals 127 = S := (xa.registers 127 (by decide) (by decide) (by decide)).trans S1
  have zero2 : x2.naturals 62 = 0 := (xa.registers 62 (by decide) (by decide) (by decide)).trans ent.zero
  have one2 : x2.naturals 63 = 1 := (xa.registers 63 (by decide) (by decide) (by decide)).trans ent.one
  have e2 := (prop2 120 (by decide) (by decide) (by decide) (Or.inl rfl)).trans ready.degreeReg
  have D2 := (prop2 134 (by decide) (by decide) (by decide) (Or.inr (by decide))).trans ready.sampleWidth
  have x1f : x1.fields = s.fields := by rw [at1]; exact (afterControls_frame s reductionSeed).2.2.1
  have x1o : x1.fieldOps = s.fieldOps := by rw [at1]; exact (afterControls_frame s reductionSeed).2.2.2.1
  have x1s : x1.fieldSpace = s.fieldSpace := by rw [at1]; exact (afterControls_frame s reductionSeed).2.2.2.2
  have pc3 : x3.pc = entry+20 := by rw [at3,(afterControls_frame x2 reductionPorts).1,xa.pc]; rfl
  have live3 : x3.status = .running := by rw [at3,(afterControls_frame x2 reductionPorts).2.1]; exact xa.live
  have x3f : x3.fields = x2.fields := by rw [at3]; exact (afterControls_frame x2 reductionPorts).2.2.1
  have x3o : x3.fieldOps = x2.fieldOps := by rw [at3]; exact (afterControls_frame x2 reductionPorts).2.2.2.1
  have x3s : x3.fieldSpace = x2.fieldSpace := by rw [at3]; exact (afterControls_frame x2 reductionPorts).2.2.2.2
  have keep3 (j : ℕ) (h : 60 ≤ j) : x3.naturals j = x2.naturals j := by
    rw [at3]
    apply ANTLocal.Ch20.EDFMachine.afterControls_preserves
    simp [reductionPorts,ANTLocal.Ch20.EDFMachine.assignmentDestination]
    omega
  have x3reg : Registers x3 e 0 U D S := by
    constructor <;> rw [at3] <;>
      simp [afterControls,reductionPorts,Assignment.apply,nextNat,e2,D2,u2,S2,zero2]
  have bound : Limits e 0 U D S W := ⟨by try dsimp [U]; omega,
    (show U+D ≤ 32*(D+1) by try dsimp [U]; omega).trans (le_max_right _ _),
    (show S+1 ≤ 32*(D+1) by try dsimp [S,U]; omega).trans (le_max_right _ _),
    Or.inr (by try dsimp [S,U]; omega),Or.inr (by rfl)⟩
  have room3 : x3.fieldSpace ≤ W := by
    rw [x3s]
    refine xa.room.trans ?_
    rw [x1s,if_pos rfl]
    apply max_le (le_max_left _ _)
    exact max_le ((show U+D ≤ 32*(D+1) by dsimp [U]; omega).trans (le_max_right _ _))
      (ready.sampleExtent.trans (le_max_left _ _))
  have xd : Outcome x3 x4 (entry+38) e 0 U D S W v g :=
    division_correct (code:=code) (input:=input) v g gm gd vd le fd x3reg bound pc3 live3 room3
      (fun i hi => by rw [x3f,xa.output i hi,if_pos rfl,x1f]; exact ready.sample i hi)
      (fun i hi => by rw [x3f,Nat.zero_add,xa.frame _ (Or.inl (by try dsimp [U]; omega)),x1f]; exact ready.modulus i (by omega))
  have x4reg (j : ℕ) (h : 60 ≤ j) : x4.naturals j = x2.naturals j :=
    (xd.naturals _ (by omega)).trans (keep3 _ h)
  have at5 : x5 = afterControls x4 remainderTransfer :=
    controls_on_run code input t4 (entry+38) remainderTransfer fp xd.pc xd.live
  have x5f : x5.fields = x4.fields := by rw [at5]; exact (afterControls_frame x4 remainderTransfer).2.2.1
  have x5o : x5.fieldOps = x4.fieldOps := by rw [at5]; exact (afterControls_frame x4 remainderTransfer).2.2.2.1
  have x5s : x5.fieldSpace = x4.fieldSpace := by rw [at5]; exact (afterControls_frame x4 remainderTransfer).2.2.2.2
  have x4e : x4.naturals 120 = e := (x4reg _ (by decide)).trans e2
  have x4u : x4.naturals 126 = U := (x4reg _ (by decide)).trans u2
  have x4zero : x4.naturals 62 = 0 := (x4reg _ (by decide)).trans zero2
  have x4one : x4.naturals 63 = 1 := (x4reg _ (by decide)).trans one2
  have ent5 : BufferEntry x5 (entry+41) (e+1) U e := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [at5,(afterControls_frame x4 remainderTransfer).1,xd.pc]; rfl
    · rw [at5,(afterControls_frame x4 remainderTransfer).2.1,xd.live]
    all_goals rw [at5]
    all_goals simp [afterControls,remainderTransfer,Assignment.apply,nextNat,x4e,x4u,x4zero,x4one]
  have xb := buffer_on_run code input t5 (entry+41) (e+1) U e true fm ent5
    (fun _ => Or.inl (by try dsimp [U]; omega))
  have clock : t+blockReductionFuel D e=t6 := by dsimp [blockReductionFuel,t1,t2,t3,t4,t5,t6]; omega
  rw [clock]
  change ReductionResult s x6 entry D e g v
  have keep5 (r : ℕ) (h : r = 120 ∨ 132 ≤ r) : x5.naturals r = x4.naturals r := by
    rw [at5]
    apply ANTLocal.Ch20.EDFMachine.afterControls_preserves
    simp [remainderTransfer,ANTLocal.Ch20.EDFMachine.assignmentDestination]
    omega
  have retReg (j : ℕ) (h : j = 120 ∨ 132 ≤ j) : x6.naturals j = s.naturals j :=
    (xb.registers j (by omega) (by omega) (by omega)).trans
      ((keep5 _ h).trans ((x4reg _ (by omega)).trans (prop2 _ (by omega) (by omega) (by omega) h)))
  have fOutside (j : ℕ) (hf : j < U ∨ U+D ≤ j) (hs : j ≠ S)
      (hm : j < e+1 ∨ e+1+e ≤ j) : x6.fields j = s.fields j := by
    rw [xb.frame _ hm,x5f,xd.fields _ hs hf,x3f,xa.frame _ hf,x1f]
  refine ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using xb.pc,xb.live,?_,?_,?_,?_,?_,
    fun r hr => retReg _ (Or.inr hr),(retReg 120 (Or.inl rfl)).trans ready.degreeReg,?_⟩
  · intro i hi
    rw [fOutside _ (Or.inl (by try dsimp [U]; omega)) (by try dsimp [S,U]; omega) (Or.inl hi)]
    exact ready.modulus i hi
  · intro i hi
    rw [xb.output i hi,if_pos rfl,x5f]
    exact xd.remainder _ hi
  · intro i lo hi
    rw [fOutside _ (Or.inl (by try dsimp [U]; omega)) (by try dsimp [S,U]; omega) (Or.inr (by omega))]
    exact ready.zero i lo hi
  · rw [xb.charge,x5o,xd.fieldOps,x3o,xa.charge,x1o]
  · refine xb.room.trans ?_
    rw [if_pos rfl,x5s]
    refine max_le xd.fieldSpace ((max_le ?_ ?_).trans (le_max_right _ _))
    · omega
    · dsimp [U]
      omega
  · intro j hj
    apply fOutside _ (Or.inr ?_) ?_ (Or.inr (by omega))
    · dsimp [U]; omega
    · dsimp [S,U]; omega

end ANTLocal.Ch20.B2Machine
end
