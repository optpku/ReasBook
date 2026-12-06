/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.TrialCode
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.PositiveCertificate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.TraceInterface
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.RandomLift
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Proposition_20_5_2
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.CharP.Lemmas


-- TraceAlgebra
@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial
open scoped BigOperators

/-- The modular trace accumulator uses Horner's rule for the additive
polynomial in characteristic two. -/
noncomputable def traceResidue {F : Type*} [Field F] (f a : F[X]) : ℕ → F[X]
  | 0 => 0
  | n+1 => a+(traceResidue f a n*traceResidue f a n)%ₘ f

theorem traceResidue_degree {F : Type*} [Field F] (f a : F[X]) (d : ℕ)
    (mono : f.Monic) (degree : f.natDegree=d) (hd : 0 < d) (hA : a.natDegree < d) (n : ℕ) :
    (traceResidue f a n).natDegree < d := by
  cases n with
  | zero => simpa [traceResidue] using hd
  | succ n =>
    rw [traceResidue]
    have nz : f≠1 := by
      intro e
      simp [e] at degree
      omega
    have h : ((traceResidue f a n*traceResidue f a n)%ₘ f).natDegree < d :=
      (natDegree_modByMonic_lt _ mono nz).trans_eq degree
    exact (natDegree_add_le _ _).trans_lt (max_lt hA h)

theorem binaryTrace_comp_mul {F : Type*} [Field F] (w k : ℕ) (a : F[X]) :
    (binaryTracePolynomial w k).comp a = ∑ i ∈ Finset.range (w*k), a^(2^i) := by
  simp [binaryTracePolynomial,sum_comp,pow_comp]

private theorem traceShift {R : Type*} [CommSemiring R] [CharP R 2]
    (a : R) (n : ℕ) :
    (∑ i∈Finset.range n, a^(2^i))*(∑ i∈Finset.range n, a^(2^i)) + a =
      ∑ i∈Finset.range (n+1), a^(2^i) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : ExpChar R 2 := ExpChar.prime Nat.prime_two
  rw [←pow_two,←frobenius_def, map_sum]
  rw [Finset.sum_range_succ' (fun i : ℕ ↦ a^(2^i)) n]
  simp only [pow_zero,pow_one]
  congr 1
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [frobenius_def,show (2:ℕ)^(i+1)=2^i*2 from pow_succ _ _,pow_mul]

theorem traceResidue_congr {F : Type*} [Field F] (charTwo : ringChar F=2)
    (f a : F[X]) (w k : ℕ) :
    AdjoinRoot.mk f (traceResidue f a (w*k)) =
      AdjoinRoot.mk f ((binaryTracePolynomial w k).comp a) := by
  rw [binaryTrace_comp_mul]
  letI : CharP F 2 := charTwo ▸ ringChar.charP F
  have hs : ∀ n, AdjoinRoot.mk f (traceResidue f a n) =
      AdjoinRoot.mk f (∑ i∈Finset.range n, a^(2^i)) := by
    intro n
    induction n with
    | zero => simp [traceResidue]
    | succ n ih =>
      rw [traceResidue,map_add]
      have modSame : AdjoinRoot.mk f ((traceResidue f a n*traceResidue f a n)%ₘ f) =
          AdjoinRoot.mk f (traceResidue f a n*traceResidue f a n) :=
        AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
      rw [modSame,map_mul,ih,←map_mul,←map_add,add_comm a,traceShift]
  exact hs _

/-- Replacing the binary trace by a congruent residue preserves the
monic factor used by the splitter. -/
theorem traceResidue_monicGCD {F : Type*} [Field F] [DecidableEq F]
    (charTwo : ringChar F=2) (f a : F[X]) (w k : ℕ) :
    monicGCD (traceResidue f a (w*k)) f =
      monicGCD ((binaryTracePolynomial w k).comp a) f := by
  let u := traceResidue f a (w*k)
  let v := (binaryTracePolynomial w k).comp a
  have dvd : f ∣ u-v := AdjoinRoot.mk_eq_mk.mp (traceResidue_congr charTwo f a w k)
  have dr : f ∣ v-u := by
    have : v-u=-(u-v) := by ring
    rw [this]
    exact dvd_neg.mpr dvd
  have fwd : EuclideanDomain.gcd u f ∣ EuclideanDomain.gcd v f := by
    apply EuclideanDomain.dvd_gcd _ (EuclideanDomain.gcd_dvd_right _ _)
    have e : v=(v-u)+u := by ring
    rw [e]
    exact dvd_add ((EuclideanDomain.gcd_dvd_right u f).trans dr) (EuclideanDomain.gcd_dvd_left _ _)
  have rev : EuclideanDomain.gcd v f ∣ EuclideanDomain.gcd u f := by
    apply EuclideanDomain.dvd_gcd _ (EuclideanDomain.gcd_dvd_right _ _)
    have e : u=(u-v)+v := by ring
    rw [e]
    exact dvd_add ((EuclideanDomain.gcd_dvd_right v f).trans dvd) (EuclideanDomain.gcd_dvd_left _ _)
  have eq : normalize (EuclideanDomain.gcd u f)=normalize (EuclideanDomain.gcd v f) :=
    normalize_eq_normalize fwd rev
  have form (p : F[X]) : normalize p=p*C p.leadingCoeff⁻¹ := by
    by_cases h : p=0
    · simp [h]
    · rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero h]
  change EuclideanDomain.gcd u f*C (EuclideanDomain.gcd u f).leadingCoeff⁻¹ =
      EuclideanDomain.gcd v f*C (EuclideanDomain.gcd v f).leadingCoeff⁻¹
  simpa only [form] using eq

end ANTLocal.Ch20.EDFMachine
end



-- TracePass
@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal.RIP

def traceSquareFuel (d : ℕ) := d*(12+7*d)+1+5+3+d*(11+7*d)+1

def tracePassFuel (d : ℕ) := 7+traceSquareFuel d+1+(8*d+1)

theorem modularProductCode_length (entry : ℕ) : (modularProductCode entry).length=43 := rfl

/-- A reusable finite list of natural assignments cannot modify a
register absent from its destination list. -/
def assignmentDestination : Assignment → ℕ
  | .const dst _ | .add dst _ _ | .sub dst _ _ | .mul dst _ _ => dst

theorem afterControls_preserves {F : Type*} (s : State F) (xs : List Assignment) (r : ℕ)
    (absent : r∉xs.map assignmentDestination) :
    (afterControls s xs).naturals r=s.naturals r := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    change (afterControls (Assignment.apply s x) xs).naturals r=_
    rw [ih _ absent.2]
    cases x <;> exact Function.update_of_ne absent.1 _ _

structure TracePassResult {F : Type*} [Field F] (s t : State F)
    (ret d : ℕ) (f a accum : F[X]) : Prop where
  pc : t.pc=ret
  live : t.status=.running
  contents : TraceMemory t d f a accum
  ports : TracePorts t d
  charge : t.fieldOps=s.fieldOps+(4*d*d+d)
  space : t.fieldSpace ≤ max s.fieldSpace (6*d+3)
  nats : ∀ r, 25 ≤ r → (r < 125 ∨ 128 < r) → t.naturals r=s.naturals r
  frame : ∀ x, 6*d+3 ≤ x → t.fields x=s.fields x

private theorem tracePass_setup_get {code : Program} {entry : ℕ}
    (fetch : ∀ j < 59, code[entry+j]?=(tracePassCode entry)[j]?) :
    ∀ i < tracePassSetup.length, code[entry+i]?=(controlTape tracePassSetup)[i]? := by
  intro i hi
  have bound : i < 7 := hi
  have len : (controlTape tracePassSetup).length=7 := rfl
  rw [fetch i (by omega)]
  simp only [tracePassCode,List.append_assoc]
  rw [List.getElem?_append_left (by omega)]

private theorem tracePass_square_get {code : Program} {entry : ℕ}
    (fetch : ∀ j < 59, code[entry+j]?=(tracePassCode entry)[j]?) :
    ∀ i < 43, code[(entry+7)+i]?=(modularProductCode (entry+7))[i]? := by
  intro i hi
  have len : (controlTape tracePassSetup).length=7 := rfl
  rw [Nat.add_assoc,fetch (7+i) (by omega)]
  simp only [tracePassCode,List.append_assoc]
  rw [List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [modularProductCode_length]; exact hi)]

private theorem tracePass_cursor_get {code : Program} {entry : ℕ}
    (fetch : ∀ j < 59, code[entry+j]?=(tracePassCode entry)[j]?) :
    code[entry+50]?=some (.natConst 125 0) := by
  rw [fetch 50 (by decide)]
  rfl

private theorem tracePass_add_get {code : Program} {entry : ℕ}
    (fetch : ∀ j < 59, code[entry+j]?=(tracePassCode entry)[j]?) :
    ∀ i < 8, code[(entry+51)+i]?=(traceAddCode (entry+51))[i]? := by
  intro i hi
  have len : (controlTape tracePassSetup).length=7 := rfl
  rw [Nat.add_assoc,fetch (51+i) (by omega)]
  simp only [tracePassCode,List.append_assoc]
  rw [List.getElem?_append_right (by omega),len,
    show 51+i-7=43+(1+i) by omega,
    List.getElem?_append_right (by rw [modularProductCode_length]; omega),
    modularProductCode_length,Nat.add_sub_cancel_left]
  rw [List.getElem?_append_right (by simp),show [Instr.natConst 125 0].length=1 from rfl,
    Nat.add_sub_cancel_left]

set_option maxHeartbeats 850000 in
private theorem tracePass_controls {F : Type*} (s : State F) (d : ℕ) (ports : TracePorts s d) :
    let u := afterControls s tracePassSetup
    u.naturals 8=d ∧ u.naturals 0=d ∧ u.naturals 4=0 ∧
    u.naturals 9=3*d+1 ∧ u.naturals 10=3*d+1 ∧
    u.naturals 11=4*d+1 ∧ u.naturals 5=6*d+1 := by
  simp [afterControls,tracePassSetup,nextNat,Assignment.apply,
    ports.width,ports.trace,ports.square,ports.temp,ports.zero]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem tracePass_correct {F : Type*} [Field F] [Fintype F] (code : Program) (input : Input F)
    (t entry d : ℕ) (f a b : F[X])
    (fetch : ∀ j < 59, code[entry+j]?=(tracePassCode entry)[j]?)
    (pc : (run code input t).pc=entry) (live : (run code input t).status=.running)
    (ports : TracePorts (run code input t) d) (mem : TraceMemory (run code input t) d f a b)
    (mono : f.Monic) (deg : f.natDegree=d) (hd : 0 < d) (small : b.natDegree < d) :
    TracePassResult (run code input t) (run code input (t+tracePassFuel d))
      (entry+59) d f a (a+(b*b)%ₘ f) := by
  let s := run code input t
  obtain ⟨tU,clockU⟩ : ∃ tU, t+7=tU := ⟨_,rfl⟩
  let u := run code input tU
  obtain ⟨tV,clockV⟩ : ∃ tV, tU+traceSquareFuel d=tV := ⟨_,rfl⟩
  let v := run code input tV
  let w := run code input (tV+1)
  let y := run code input (tV+1+(8*d+1))
  have ran : u=afterControls s tracePassSetup := by
    change run code input tU=_
    rw [←clockU]
    exact controls_on_run code input t entry tracePassSetup (tracePass_setup_get fetch) pc live
  obtain ⟨up,ul,uf,uo,us⟩ := afterControls_frame s tracePassSetup
  change (afterControls s tracePassSetup).pc=s.pc+7 at up
  rw [←ran] at up ul uf uo us
  have uhi (r : ℕ) (hr : 25 ≤ r) : u.naturals r=s.naturals r := by
    rw [ran]
    apply afterControls_preserves
    simp [tracePassSetup,assignmentDestination]
    omega
  have uPC := up.trans (congrArg (·+7) pc)
  have uLive := ul.trans live
  have low := tracePass_controls s d ports
  rw [←ran] at low
  obtain ⟨r8,r0,r4,r9,r10,r11,r5⟩ := low
  have zc (i : ℕ) (hi : i < 2*d) : u.fields (4*d+1+i)=0 := by
    rw [uf]
    exact mem.workZero i hi
  have bc (i : ℕ) (hi : i < d) : u.fields (3*d+1+i)=b.coeff i := by
    rw [uf]
    exact mem.trace i hi
  have fc (i : ℕ) (hi : i < d) : u.fields i=f.coeff i := by
    rw [uf]
    exact mem.modulus i (by omega)
  have square := FrobeniusMachine.modularProduct_correct code input tU (entry+7) d
    (3*d+1) (3*d+1) (4*d+1) (6*d+1) b b f (tracePass_square_get fetch) uPC uLive r8 r0 r4
      r9 r10 r11 r5 (by omega) (by omega) (by omega) (by omega) small small mono deg bc bc fc zc
  have squareHigh := FrobeniusMachine.modularProduct_preservesHigh code input tU (entry+7) d
    (3*d+1) (3*d+1) (4*d+1) (6*d+1) (tracePass_square_get fetch) uPC uLive r8 r0 r4
      r9 r10 r11 r5 (by omega) (by omega) (by omega) (by omega)
  have clock : tU+d*(12+7*d)+1+5+3+d*(11+7*d)+1=tV := by
    rw [←clockV]
    unfold traceSquareFuel
    omega
  dsimp only at square squareHigh
  rw [clock] at square squareHigh
  obtain ⟨vpc,vl,vo,vs,coeff,vframe,_⟩ := square
  have vv : v.pc=entry+50 := vpc.trans (by omega)
  have vLive : v.status=.running := vl
  have vw : w=nextNat v 125 0 := by
    change step code v=nextNat v 125 0
    simp [step,vLive,vv,tracePass_cursor_get fetch]
  have wFields : w.fields=v.fields := by rw [vw] <;> rfl
  have wOps : w.fieldOps=v.fieldOps := by rw [vw] <;> rfl
  have wSpace : w.fieldSpace=v.fieldSpace := by rw [vw] <;> rfl
  have wregs (r : ℕ) (hr : 25 ≤ r) (ne : r≠125) : w.naturals r=s.naturals r := by
    rw [vw]
    change Function.update v.naturals 125 0 r=s.naturals r
    rw [Function.update_of_ne ne]
    exact (squareHigh r (by omega)).trans (uhi r hr)
  have wports : TracePorts w d := ports.congr (fun r h ↦ wregs r (by simp at h; omega) (by simp at h; omega))
  have wPc : w.pc=entry+51 := by
    rw [vw]
    change v.pc+1=_
    rw [vv]
  have wLive : w.status=.running := by rw [vw]; exact vl
  have ready : TraceAddEntry w (entry+51) d (d+1) (4*d+1) (3*d+1) 0 :=
    ⟨wPc,wLive,wports.width,wports.sample,wports.square,wports.trace,wports.one,by rw [vw]; simp [nextNat]⟩
  have sum : TraceAddResult w y (entry+51+8) d (d+1) (4*d+1) (3*d+1) :=
    traceAdd_correct code input (tV+1) (entry+51) d (d+1) (4*d+1) (3*d+1)
      (tracePass_add_get fetch) ready (by omega) (by omega) (by omega)
  have saved (x : ℕ) (ha : x < 3*d+1 ∨ 4*d+1 ≤ x) (hb : x < 4*d+1 ∨ 6*d+1 ≤ x)
      (hc : x≠6*d+1) (he : x≠6*d+2) : y.fields x=s.fields x := by
    have eq := sum.frame x (by omega) (by omega)
    rw [wFields] at eq
    exact eq.trans ((vframe x hc (by omega) (by omega)).trans (congrFun uf x))
  have sNat (r : ℕ) (hr : 25 ≤ r) (away : r < 125 ∨ 128 < r) : y.naturals r=s.naturals r :=
    (sum.naturals _ away).trans (wregs _ hr (by omega))
  have degreeSquare : ((b*b)%ₘ f).natDegree < d := by
    rw [←deg]
    apply natDegree_modByMonic_lt _ mono
    intro eq
    simp [eq] at deg
    omega
  have yMem : TraceMemory y d f a (a+(b*b)%ₘ f) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      rw [saved i (by omega) (by omega) (by omega) (by omega),mem.modulus i hi]
    · intro i hi
      rw [saved _ (by omega) (by omega) (by omega) (by omega),mem.sample i hi]
    · intro i hi
      rw [sum.trace _ hi,coeff_add,wFields]
      rw [coeff _ (by omega),
        vframe _ (by omega) (by omega) (by omega),uf,mem.sample i hi]
    · intro i hi
      by_cases lo : i < d
      · exact sum.scratch i lo
      · have high : ((b*b)%ₘ f).natDegree < i := by omega
        rw [sum.frame _ (by omega) (by omega),wFields,coeff i hi,coeff_eq_zero_of_natDegree_lt high]
  have new : TracePassResult s y (entry+59) d f a (a+(b*b)%ₘ f) := by
    refine ⟨sum.pc.trans (by omega),sum.live,yMem,ports.congr ?_,?_,?_,sNat,?_⟩
    · intro r hr
      simp at hr
      apply sNat <;> omega
    · rw [sum.charge,wOps,vo,uo]
      omega
    · refine sum.space.trans (max_le ?_ ?_)
      · rw [wSpace]
        exact vs.trans (by rw [us])
      · omega
    · intro x hi
      exact saved x (by omega) (by omega) (by omega) (by omega)
  have endClock : t+tracePassFuel d=tV+1+(8*d+1) := by
    rw [←clockV,←clockU]
    unfold tracePassFuel
    omega
  rw [endClock]
  exact new

end ANTLocal.Ch20.EDFMachine
end



-- TraceLoop
@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation.FieldRAM

def traceLoopFuel (d n : ℕ) : ℕ := n*(tracePassFuel d+3)+1

private theorem TraceMemory.changeFrame {F : Type*} [Field F] {s z : State F}
    {d : ℕ} {f a accum : F[X]} (old : TraceMemory s d f a accum) (fields : z.fields=s.fields) :
    TraceMemory z d f a accum := by
  constructor
  · rw [fields]; exact old.modulus
  · rw [fields]; exact old.sample
  · rw [fields]; exact old.trace
  · rw [fields]; exact old.workZero

structure TraceLoopResult {F : Type*} [Field F] (s t : State F)
    (ret d n : ℕ) (f a : F[X]) : Prop where
  pc : t.pc=ret
  live : t.status=.running
  contents : TraceMemory t d f a (traceResidue f a n)
  ports : TracePorts t d
  charge : t.fieldOps=s.fieldOps+n*(4*d*d+d)
  space : t.fieldSpace ≤ max s.fieldSpace (6*d+3)
  nats : ∀ r, 25 ≤ r → (r < 125 ∨ 128 < r) → r≠131 → t.naturals r=s.naturals r
  frame : ∀ x, 6*d+3 ≤ x → t.fields x=s.fields x

private theorem traceLoop_pass_get {code : Program} {entry : ℕ}
    (fetch : ∀ j < 62, code[entry+j]?=(traceLoopCode entry)[j]?) :
    ∀ j < 59, code[(entry+1)+j]?=(tracePassCode (entry+1))[j]? := by
  intro j hj
  rw [Nat.add_assoc,fetch (1+j) (by omega)]
  simp only [traceLoopCode,List.append_assoc]
  rw [List.getElem?_append_right (by simp),show [Instr.branchNatEq 131 130 (entry+62) (entry+1)].length=1 from rfl,
    Nat.add_sub_cancel_left,List.getElem?_append_left (by rwa [tracePassCode_length])]

set_option maxHeartbeats 800000 in
private theorem traceLoop_row {F : Type*} [Field F] [Fintype F] (code : Program) (input : Input F)
    (t entry d count : ℕ) (f a b : F[X])
    (fetch : ∀ j < 62, code[entry+j]?=(traceLoopCode entry)[j]?)
    (pc : (run code input t).pc=entry) (live : (run code input t).status=.running)
    (ports : TracePorts (run code input t) d) (mem : TraceMemory (run code input t) d f a b)
    (remaining : (run code input t).naturals 131=count+1)
    (mono : f.Monic) (deg : f.natDegree=d) (hd : 0 < d) (small : b.natDegree < d) :
    let y := run code input (t+(tracePassFuel d+3))
    y.pc=entry ∧ y.status=.running ∧ TraceMemory y d f a (a+(b*b)%ₘ f) ∧ TracePorts y d ∧
    y.fieldOps=(run code input t).fieldOps+(4*d*d+d) ∧
    y.fieldSpace ≤ max (run code input t).fieldSpace (6*d+3) ∧
    (∀ r, 25 ≤ r → (r < 125 ∨ 128 < r) → r≠131 → y.naturals r=(run code input t).naturals r) ∧
    (∀ x, 6*d+3 ≤ x → y.fields x=(run code input t).fields x) ∧
    y.naturals 131=count := by
  let s := run code input t
  let u := run code input (t+1)
  have e0 : code[entry]?=some (.branchNatEq 131 130 (entry+62) (entry+1)) := by
    simpa [traceLoopCode] using fetch 0 (by decide)
  have enter : u={s with pc:=entry+1} := by
    change run code input (t+1)=_
    rw [run]
    simp [step,pc,live,e0,remaining,ports.zero,s]
  have uNats : u.naturals=s.naturals := by rw [enter]
  have uFields : u.fields=s.fields := by rw [enter]
  have uOps : u.fieldOps=s.fieldOps := by rw [enter]
  have uSpace : u.fieldSpace=s.fieldSpace := by rw [enter]
  let tV := t+1+tracePassFuel d
  let v := run code input tV
  have result : TracePassResult u v (entry+1+59) d f a (a+(b*b)%ₘ f) :=
    tracePass_correct code input (t+1) (entry+1) d f a b (traceLoop_pass_get fetch)
      (show u.pc=entry+1 by rw [enter]) (show u.status=.running by rw [enter]; exact live)
      (ports.congr (fun r _ ↦ congrFun uNats r)) (mem.changeFrame uFields)
      mono deg hd small
  have vPC : v.pc=entry+60 := result.pc.trans (by omega)
  have vCount : v.naturals 131=count+1 := by
    rw [result.nats 131 (by decide) (Or.inr (by decide)),uNats]
    exact remaining
  have e1 : code[entry+60]?=some (.natSub 131 131 124) := by
    rw [fetch 60 (by decide)]
    rfl
  have e2 : code[entry+61]?=some (.jump entry) := by
    rw [fetch 61 (by decide)]
    rfl
  have finish : run code input (tV+2) =
      { v with pc:=entry, naturals:=Function.update v.naturals 131 count } := by
    change step code (step code v)=_
    simp [step,vPC,result.live,e1,e2,nextNat,vCount,result.ports.one]
  have clock : t+(tracePassFuel d+3)=tV+2 := by dsimp [tV]; omega
  dsimp only
  rw [clock,finish]
  refine ⟨rfl,result.live,result.contents.changeFrame rfl,result.ports.congr ?_,?_,?_,?_,?_,by simp⟩
  · intro r hr
    change Function.update v.naturals 131 count r=v.naturals r
    rw [Function.update_of_ne (by simp at hr; omega)]
  · change v.fieldOps=s.fieldOps+(4*d*d+d)
    rw [result.charge,uOps]
  · change v.fieldSpace≤max s.fieldSpace (6*d+3)
    simpa only [uSpace] using result.space
  · intro r hr away ne
    change Function.update v.naturals 131 count r=s.naturals r
    rw [Function.update_of_ne ne,result.nats r hr away,uNats]
  · intro x hx
    change v.fields x=s.fields x
    rw [result.frame x hx,uFields]

set_option maxHeartbeats 1200000 in
theorem traceLoop_correct {F : Type*} [Field F] [Fintype F] (code : Program) (input : Input F)
    (t entry d n : ℕ) (f a : F[X])
    (fetch : ∀ j < 62, code[entry+j]?=(traceLoopCode entry)[j]?)
    (pc : (run code input t).pc=entry) (live : (run code input t).status=.running)
    (ports : TracePorts (run code input t) d)
    (mem : TraceMemory (run code input t) d f a 0)
    (remaining : (run code input t).naturals 131=n)
    (mono : f.Monic) (deg : f.natDegree=d) (hd : 0 < d) (small : a.natDegree < d) :
    TraceLoopResult (run code input t) (run code input (t+traceLoopFuel d n)) (entry+62) d n f a := by
  let s := run code input t
  let each := tracePassFuel d+3
  have invariant : ∀ j ≤ n,
      let z := run code input (t+j*each)
      z.pc=entry ∧ z.status=.running ∧ TracePorts z d ∧
      TraceMemory z d f a (traceResidue f a j) ∧ z.naturals 131=n-j ∧
      z.fieldOps=s.fieldOps+j*(4*d*d+d) ∧ z.fieldSpace ≤ max s.fieldSpace (6*d+3) ∧
      (∀ r, 25 ≤ r → (r < 125 ∨ 128 < r) → r≠131 → z.naturals r=s.naturals r) ∧
      ∀ x, 6*d+3 ≤ x → z.fields x=s.fields x := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.zero_mul,Nat.add_zero,Nat.sub_zero,traceResidue]
      exact ⟨pc,live,ports,mem,remaining,rfl,le_max_left _ _,fun _ _ _ _ ↦ rfl,fun _ _ ↦ rfl⟩
    | succ j ih =>
      intro hj
      let tj := t+j*each
      let z := run code input tj
      obtain ⟨zpc,zl,zports,zmem,zrem,zop,zs,zh,zf⟩ := ih (by omega)
      have nextCount : z.naturals 131=(n-(j+1))+1 := by change z.naturals 131=n-j at zrem; omega
      have result := traceLoop_row code input tj entry d (n-(j+1)) f a (traceResidue f a j)
        fetch zpc zl zports zmem nextCount mono deg hd (traceResidue_degree f a d mono deg hd small j)
      obtain ⟨rp,rl,rm,rr,ro,rs,rn,rf,newCount⟩ := result
      have clock : t+(j+1)*each=tj+(tracePassFuel d+3) := by
        rw [Nat.add_mul,one_mul]
        simp only [tj,each,Nat.add_assoc]
      dsimp only
      rw [clock]
      refine ⟨rp,rl,rr,rm,newCount,?_,?_,?_,?_⟩
      · rw [ro,zop,Nat.add_mul,one_mul,Nat.add_assoc]
      · exact rs.trans (max_le zs (le_max_right _ _))
      · intro r hr away ne
        exact (rn r hr away ne).trans (zh r hr away ne)
      · intro x hx
        exact (rf x hx).trans (zf x hx)
  obtain ⟨p,l,r,m,count,ops,space,nats,fields⟩ := invariant n (le_refl _)
  have e0 : code[entry]?=some (.branchNatEq 131 130 (entry+62) (entry+1)) := by
    simpa [traceLoopCode] using fetch 0 (by decide)
  have exit : run code input (t+traceLoopFuel d n) =
      { run code input (t+n*each) with pc:=entry+62 } := by
    unfold traceLoopFuel
    rw [←Nat.add_assoc,run]
    simp [each,step,p,l,e0,count,r.zero]
  rw [exit]
  exact ⟨rfl,l,m.changeFrame rfl,r.congr (fun _ _ ↦ rfl),ops,space,nats,fields⟩

end ANTLocal.Ch20.EDFMachine
end



-- SplitGcd
@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.FrobeniusTestMachine ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.FrobeniusMachine.IPTInput
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder ANTLocal.Ch20.DistinctDegree

/-- Dense binary-trace comparison. There is no subtraction by X in this
comparison. The trace polynomial itself is the first Euclidean operand. -/
structure TraceGcdResult {F : Type*} [Field F] [DecidableEq F]
    (s z : State F) (ret d : ℕ) (f trace : F[X]) : Prop where
  pc : z.pc=ret
  live : z.status=.running
  gcdWidth : z.naturals 0=width (packedGcd trace f)
  gcdCoefficients : ∀ i < d+1, z.fields i=(packedGcd trace f).coeff i
  gcdFits : width (packedGcd trace f) ≤ d+1
  saved : ∀ i < d+1, z.fields (10*d+2+i)=f.coeff i
  charge : z.fieldOps ≤ s.fieldOps+IPTCost.denseGcdCount (d+1)
  space : z.fieldSpace ≤ max s.fieldSpace (11*d+3)
  nats : ∀ r, 60 ≤ r → z.naturals r=s.naturals r
  frame : ∀ x, 11*d+3 ≤ x → z.fields x=s.fields x

private theorem traceCompareSetup_get {code : Program} {entry : ℕ}
    (fetch : ∀ j < 93, code[entry+j]?=(traceGcdCode entry)[j]?) :
    ∀ j < traceCompareSetup.length, code[entry+j]?=(controlTape traceCompareSetup)[j]? := by
  intro j hj
  have width : j < 5 := hj
  have len : (controlTape traceCompareSetup).length=5 := rfl
  rw [fetch j (by omega)]
  simp only [traceGcdCode,List.append_assoc]
  rw [List.getElem?_append_left (by omega)]

private theorem traceComparePacking_get {code : Program} {entry : ℕ}
    (fetch : ∀ j < 93, code[entry+j]?=(traceGcdCode entry)[j]?) :
    ∀ j < 40, code[(entry+5)+j]?=(comparePackingCode (entry+5))[j]? := by
  intro j hj
  have left : (controlTape traceCompareSetup).length=5 := rfl
  have right : (comparePackingCode (entry+5)).length=40 := rfl
  rw [Nat.add_assoc,fetch (5+j) (by omega)]
  simp only [traceGcdCode,List.append_assoc]
  rw [List.getElem?_append_right (by omega),left,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)]

private theorem traceGcdEuclidean_get {code : Program} {entry : ℕ}
    (fetch : ∀ j < 93, code[entry+j]?=(traceGcdCode entry)[j]?) :
    ∀ j < 48, code[(entry+45)+j]? =
      (denseGcdUnitProgram[j]?).map (comparisonRelocate (entry+45) (entry+45+48)) := by
  intro j hj
  have left : (controlTape traceCompareSetup).length=5 := rfl
  have right : (comparePackingCode (entry+5)).length=40 := rfl
  rw [Nat.add_assoc,fetch (45+j) (by omega)]
  simp only [traceGcdCode,List.append_assoc]
  rw [List.getElem?_append_right (by omega),left,show 45+j-5=40+j by omega,
    List.getElem?_append_right (by omega),right,Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_take_of_lt hj]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem traceGcd_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F] (code : Program) (input : Input F)
    (t entry d : ℕ) (f trace : F[X])
    (fetch : ∀ j < 93, code[entry+j]?=(traceGcdCode entry)[j]?)
    (pc : (run code input t).pc=entry) (live : (run code input t).status=.running)
    (ports : TracePorts (run code input t) d)
    (fmem : ∀ i < d+1, (run code input t).fields i=f.coeff i)
    (tmem : ∀ i < d, (run code input t).fields (3*d+1+i)=trace.coeff i)
    (mono : f.Monic) (deg : f.natDegree=d) (hd : 0 < d) (small : trace.natDegree < d) :
    ∃ fuel, TraceGcdResult (run code input t) (run code input (t+fuel)) (entry+93) d f trace := by
  let s := run code input t
  obtain ⟨tu,clockU⟩ : ∃ tu, t+5=tu := ⟨_,rfl⟩
  let u := run code input tu
  obtain ⟨hm,clockM⟩ : ∃ hm, tu+comparePackingFuel d=hm := ⟨_,rfl⟩
  let m := run code input hm
  have ctl : u=afterControls s traceCompareSetup := by
    change run code input tu=_
    rw [←clockU]
    exact controls_on_run code input t entry traceCompareSetup (traceCompareSetup_get fetch) pc live
  obtain ⟨up,ur,uf,uo,us⟩ := afterControls_frame s traceCompareSetup
  change (afterControls s traceCompareSetup).pc=s.pc+5 at up
  rw [←ctl] at up ur uf uo us
  have uh (r : ℕ) (hr : 60 ≤ r) : u.naturals r=s.naturals r := by
    rw [ctl]
    apply afterControls_preserves
    simp [traceCompareSetup,assignmentDestination]
    omega
  have regs : u.naturals 17=d ∧ u.naturals 18=3*d+1 ∧ u.naturals 20=9*d+1 := by
    rw [ctl]
    have p : TracePorts s d := ports
    simp [afterControls,traceCompareSetup,Assignment.apply,nextNat,
      p.width,p.trace,p.one,p.zero]
  obtain ⟨r17,r18,r20⟩ := regs
  have packed := comparePacking_framed (traceComparePacking_get fetch) tu d hd
    (up.trans (congrArg (·+5) pc)) (ur.trans live) r17 r18 r20
  dsimp only at packed
  rw [clockM] at packed
  obtain ⟨mp,mr,mo,ms,mr0,mr1,mpreserve,mleft,mend,mright,msaved,mframe⟩ := packed
  have fw : width f=d+1 := by simp [width,mono.ne_zero,deg]
  have tw : width trace ≤ d+1 := by unfold width; split_ifs <;> omega
  have mright' : ∀ j < width f, m.fields (d+1+j)=f.coeff j := by
    intro j hj
    rw [fw] at hj
    rw [mright _ hj,uf,fmem _ hj]
  have mleft' : ∀ j < d+1, m.fields j=trace.coeff j := by
    intro j hj
    by_cases h : j=d
    · subst j
      rw [mend,coeff_eq_zero_of_natDegree_lt small]
    · rw [mleft _ (by omega),uf,tmem _ (by omega)]
  obtain ⟨fuel,_,zp,zl,_,_,zo,zs,zh,zf,zwidth,zcoeff,zfit⟩ :=
    linkedGcdUnit_packed code input hm (entry+45) (d+1) trace f mono.ne_zero tw fw.le
      (traceGcdEuclidean_get fetch) (mp.trans (by omega)) mr mr0 (mr1.trans fw.symm) mleft' mright'
  refine ⟨5+comparePackingFuel d+fuel,?_⟩
  have clock : t+(5+comparePackingFuel d+fuel)=hm+fuel := by rw [←clockM,←clockU]; omega
  rw [clock]
  refine ⟨zp.trans (by omega),zl,zwidth,zcoeff,zfit,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [zf _ (by omega),msaved _ hi,uf,fmem i hi]
  · have controlOps : (run code input tu).fieldOps=(run code input t).fieldOps := uo
    simpa only [mo,controlOps,IPTCost.denseGcdCount] using zo
  · have controlSpace : (run code input tu).fieldSpace=(run code input t).fieldSpace := us
    rw [controlSpace] at ms
    refine zs.trans (max_le ms ?_)
    exact (show 2*(d+1)+2 ≤ 11*d+3 by omega).trans (le_max_right _ _)
  · intro r hr
    exact (zh r (by omega)).trans ((mpreserve r (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (uh r hr))
  · intro x hx
    rw [zf _ (by omega),mframe _ (by omega) (Or.inr hx),uf]

end ANTLocal.Ch20.EDFMachine
end



-- SplitDivide
@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch20.DdfMachine
open ANTLocal.Ch20.Proposal.RIP ANTLocal.Ch20.DistinctDegree
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder

/-- The Euclidean machine can return a nonmonic gcd, in reversed argument
order. Scaling this bank produces the monic gcd used by the source splitter. -/
theorem traceSplit_normalizes {F : Type*} [Field F] [DecidableEq F] (trace f : F[X])
    (fnz : f≠0) :
    let p := packedGcd trace f
    p≠0 ∧ p*C p.leadingCoeff⁻¹=monicGCD trace f ∧ monicGCD trace f∣f := by
  let p := packedGcd trace f
  let q := EuclideanDomain.gcd trace f
  have pa : p∣trace := by
    letI : DecidableEq F := fun x y ↦ Classical.propDecidable (x=y)
    exact EuclideanDomain.gcd_dvd_right f trace
  have pf : p∣f := by
    letI : DecidableEq F := fun x y ↦ Classical.propDecidable (x=y)
    exact EuclideanDomain.gcd_dvd_left f trace
  have qa : q∣trace := EuclideanDomain.gcd_dvd_left trace f
  have qf : q∣f := EuclideanDomain.gcd_dvd_right trace f
  have pnz : p≠0 := fun h ↦ fnz (zero_dvd_iff.mp (h ▸ pf))
  have qnz : q≠0 := fun h ↦ fnz (zero_dvd_iff.mp (h ▸ qf))
  have qp : q∣p := by
    letI : DecidableEq F := fun x y ↦ Classical.propDecidable (x=y)
    exact EuclideanDomain.dvd_gcd qf qa
  have norms : normalize p=normalize q := normalize_eq_normalize (EuclideanDomain.dvd_gcd pa pf) qp
  have np : normalize p=p*C p.leadingCoeff⁻¹ := by
    rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero pnz]
  have nq : normalize q=monicGCD trace f := by
    change normalize q=q*C q.leadingCoeff⁻¹
    rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero qnz]
  refine ⟨pnz,np.symm.trans (norms.trans nq),?_⟩
  rw [←nq,normalize_dvd_iff]
  exact qf

structure TraceDivideResult {F : Type*} [Field F] (s z : State F)
    (ret d : ℕ) (f h : F[X]) : Prop where
  pc : z.pc=ret
  live : z.status=.running
  leftMono : h.Monic
  rightMono : (f/h).Monic
  product : h*(f/h)=f
  leftDegree : z.naturals 8=h.natDegree
  rightDegree : (f/h).natDegree=d-h.natDegree
  leftCoefficients : ∀ i < d+1, z.fields i=h.coeff i
  rightCoefficients : ∀ i < d+1-h.natDegree, z.fields (10*d+2+(h.natDegree+i))=(f/h).coeff i
  remainder : ∀ i < h.natDegree, z.fields (10*d+2+i)=0
  charge : z.fieldOps=s.fieldOps+(h.natDegree+1)+2*h.natDegree*(d+1-h.natDegree)
  space : z.fieldSpace ≤ max s.fieldSpace (11*d+4)
  nats : ∀ r, 60 ≤ r → r≠61 → z.naturals r=s.naturals r
  frame : ∀ x, 11*d+4 ≤ x → z.fields x=s.fields x

private theorem traceDivide_reduce_get {code : Program} {entry ret : ℕ}
    (fetch : ∀ j < 40, code[entry+j]?=(traceDivideCode entry ret)[j]?) :
    ∀ j < 9, code[entry+j]?=(normalizePackedCode entry)[j]? := by
  intro j hj
  have len : (normalizePackedCode entry).length=9 := rfl
  rw [fetch j (by omega)]
  simp only [traceDivideCode,List.append_assoc]
  rw [List.getElem?_append_left (by omega)]

private theorem traceDivide_setup_get {code : Program} {entry ret : ℕ}
    (fetch : ∀ j < 40, code[entry+j]?=(traceDivideCode entry ret)[j]?) :
    ∀ j < traceDivideSetup.length, code[(entry+9)+j]?=(controlTape traceDivideSetup)[j]? := by
  intro j hj
  have hj' : j < 13 := hj
  have left : (normalizePackedCode entry).length=9 := rfl
  have right : (controlTape traceDivideSetup).length=13 := rfl
  rw [Nat.add_assoc,fetch (9+j) (by omega)]
  simp only [traceDivideCode,List.append_assoc]
  rw [List.getElem?_append_right (by omega),left,Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)]

private theorem traceDivide_div_get {code : Program} {entry ret : ℕ}
    (fetch : ∀ j < 40, code[entry+j]?=(traceDivideCode entry ret)[j]?) :
    ∀ j < 18, code[(entry+22)+j]?=(Quotient.quotientCode (entry+22) ret)[j]? := by
  intro j hj
  have left : (normalizePackedCode entry ++ controlTape traceDivideSetup).length=22 := rfl
  rw [Nat.add_assoc,fetch (22+j) (by omega),traceDivideCode,List.getElem?_append_right (by omega),
    left,Nat.add_sub_cancel_left]

private theorem traceDivision_registers {F : Type*} (s : State F) (d e : ℕ)
    (ports : TracePorts s d) (width : s.naturals 0=e+1) :
    Quotient.Registers (afterControls s traceDivideSetup) e 0 (10*d+2) (d+1) (11*d+3) := by
  constructor <;>
    simp [afterControls,traceDivideSetup,exactQuotientSetup,Assignment.apply,nextNat,
      ports.width,ports.zero,width]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem traceDivide_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (t entry ret d : ℕ) (f trace : F[X])
    (fetch : ∀ j < 40, code[entry+j]?=(traceDivideCode entry ret)[j]?)
    (pc : (run code input t).pc=entry) (live : (run code input t).status=.running)
    (ports : TracePorts (run code input t) d)
    (gwidth : (run code input t).naturals 0=width (packedGcd trace f))
    (gcoeff : ∀ i < d+1, (run code input t).fields i=(packedGcd trace f).coeff i)
    (gfits : width (packedGcd trace f) ≤ d+1)
    (saved : ∀ i < d+1, (run code input t).fields (10*d+2+i)=f.coeff i)
    (mf : f.Monic) (df : f.natDegree=d) :
    let h := monicGCD trace f
    let fuel := normalizePackedFuel (h.natDegree+1)+13+Quotient.quotientFuel h.natDegree (d+1)
    TraceDivideResult (run code input t) (run code input (t+fuel)) ret d f h := by
  let s := run code input t
  let p := packedGcd trace f
  let h := monicGCD trace f
  let e := h.natDegree
  obtain ⟨pne,norm,divides⟩ := traceSplit_normalizes trace f mf.ne_zero
  have normH : p*C p.leadingCoeff⁻¹=h := norm
  have pWidth : width p=p.natDegree+1 := if_neg pne
  have pDegree : p.natDegree=e :=
    (natDegree_mul_leadingCoeff_self_inv p).symm.trans (congrArg Polynomial.natDegree norm)
  have we : s.naturals 0=e+1 := gwidth.trans (pWidth.trans (congrArg (·+1) pDegree))
  have wle : e+1 ≤ d+1 := by rw [←pDegree,←pWidth]; exact gfits
  have pivot : s.fields (e+1-1)≠0 := by
    rw [Nat.add_sub_cancel,←pDegree,gcoeff _ (by omega),coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr pne
  have hMono : h.Monic := by rw [←normH]; exact monic_mul_leadingCoeff_inv pne
  have modZero : f%ₘ h=0 := (modByMonic_eq_zero_iff_dvd hMono).mpr divides
  have toDiv : f/ₘ h=f/h := divByMonic_eq_div _ hMono
  have split : h*(f/h)=f := by
    simpa only [modZero,zero_add,toDiv] using modByMonic_add_div f h
  have qMono : (f/h).Monic := by
    rw [←toDiv]
    exact (leadingCoeff_divByMonic_of_monic hMono (degree_le_of_dvd divides mf.ne_zero)).trans mf
  obtain ⟨nt,clockN⟩ : ∃ nt, t+normalizePackedFuel (e+1)=nt := ⟨_,rfl⟩
  let n := run code input nt
  obtain ⟨ut,clockU⟩ : ∃ ut, nt+13=ut := ⟨_,rfl⟩
  let u := run code input ut
  have normalized : NormalizePackedResult s n entry (e+1) := by
    change NormalizePackedResult s (run code input nt) entry (e+1)
    rw [←clockN]
    exact normalizePacked_executes code input t entry (e+1) (traceDivide_reduce_get fetch)
      pc live we (by omega) pivot
  have normalizedFields (i : ℕ) (hi : i < d+1) : n.fields i=h.coeff i := by
    by_cases lo : i < e+1
    · rw [normalized.scaled i lo,Nat.add_sub_cancel,←pDegree,gcoeff _ hi,
        gcoeff _ (by omega),coeff_natDegree,←normH,coeff_mul_C]
    · have big : e < i := by omega
      have large : p.natDegree < i := pDegree.trans_lt big
      rw [normalized.fields _ (by omega),gcoeff _ hi,
        coeff_eq_zero_of_natDegree_lt large,
        coeff_eq_zero_of_natDegree_lt (show h.natDegree < i from big)]
  have nPorts : TracePorts n d := ports.congr (fun r hr ↦
    normalized.naturals r (by simp at hr; omega) (by simp at hr; omega) (by simp at hr; omega))
  have ctl : u=afterControls n traceDivideSetup := by
    change run code input ut=_
    rw [←clockU]
    exact controls_on_run code input nt (entry+9) traceDivideSetup (traceDivide_setup_get fetch)
      normalized.pc normalized.running
  obtain ⟨up,ur,uf,uo,us⟩ := afterControls_frame n traceDivideSetup
  change (afterControls n traceDivideSetup).pc=n.pc+13 at up
  rw [←ctl] at up ur uf uo us
  have regs := traceDivision_registers n d e nPorts normalized.width
  rw [←ctl] at regs
  let cap := max s.fieldSpace (11*d+4)
  have sn : n.fieldSpace ≤ cap := by
    rw [normalized.space]
    exact max_le (le_max_left _ _) (show e+1 ≤ cap by dsimp [cap]; omega)
  have su : u.fieldSpace ≤ cap := us.le.trans sn
  have lim : Quotient.Limits e 0 (10*d+2) (d+1) (11*d+3) cap :=
    ⟨by omega,by dsimp [cap]; omega,by dsimp [cap]; omega,Or.inr (by omega),Or.inr (by omega)⟩
  have fit : f.degree < ((d+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree mf.ne_zero,df]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self d)
  have dividend (i : ℕ) (hi : i < d+1) : u.fields (10*d+2+i)=f.coeff i := by
    rw [uf,normalized.fields _ (by omega),saved i hi]
  have divisor (i : ℕ) (hi : i < e) : u.fields (0+i)=h.coeff i := by
    rw [Nat.zero_add,uf,normalizedFields _ (by omega)]
  have quotient := Quotient.division_correct (code:=code) (input:=input) (time:=ut) f h hMono rfl
    fit (by omega) (traceDivide_div_get fetch) regs lim
    (up.trans (by rw [normalized.pc])) (ur.trans normalized.running) su dividend divisor
  let z := run code input (ut+Quotient.quotientFuel e (d+1))
  have nframe (i : ℕ) (hi : 60 ≤ i) (ne : i≠61) : u.naturals i=s.naturals i := by
    rw [ctl]
    have safe : i∉traceDivideSetup.map assignmentDestination := by
      simp [traceDivideSetup,exactQuotientSetup,assignmentDestination]
      omega
    exact (afterControls_preserves _ _ _ safe).trans
      (normalized.naturals i (by omega) (by omega) (by omega))
  have done : TraceDivideResult s z ret d f h := by
    refine ⟨quotient.pc,quotient.live,hMono,qMono,split,?_,?_,?_,?_,?_,?_,quotient.fieldSpace,?_,?_⟩
    · exact (quotient.naturals 8 (by decide)).trans regs.degree
    · rw [←toDiv,natDegree_divByMonic _ hMono,df]
    · intro i hi
      rw [quotient.fields _ (by omega) (Or.inl (by omega)),uf,normalizedFields _ hi]
    · intro i hi
      rw [←toDiv]
      exact quotient.quotient i hi
    · intro i hi
      rw [quotient.remainder i hi,modZero,coeff_zero]
    · rw [quotient.fieldOps,uo,normalized.ops]
    · intro r low away
      exact (quotient.naturals r (by omega)).trans (nframe r low away)
    · intro x hi
      rw [quotient.fields _ (by omega) (Or.inr (by omega)),uf,normalized.fields _ (by omega)]
  have finish : t+(normalizePackedFuel (e+1)+13+Quotient.quotientFuel e (d+1)) =
      ut+Quotient.quotientFuel e (d+1) := by rw [←clockU,←clockN]; omega
  change TraceDivideResult s (run code input (t+
    (normalizePackedFuel (e+1)+13+Quotient.quotientFuel e (d+1)))) ret d f h
  rw [finish]
  exact done

end ANTLocal.Ch20.EDFMachine
end



-- Trial
@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation.FieldRAM

/-- Deterministic continuation after sampling one field polynomial for a
selected block. The original block outside the scratch interval is framed. -/
def traceTrialBudget (d n : ℕ) : ℕ :=
  n*(4*d*d+d)+IPTCost.denseGcdCount (d+1)+(d+1)+2*d*(d+1)

/-- The d additional charges account for all independent coefficient draws.
The trial bound is quadratic in the selected block degree. -/
theorem traceTrialBudget_counted_le (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    traceTrialBudget d n+d ≤ 47*d^2*n := by
  have dSquare : d ≤ d^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left d (show 1 ≤ d by omega)
  have oneSquare : 1 ≤ d^2 := (show 1 ≤ d by omega).trans dSquare
  have trace : 4*d*d+d ≤ 5*d^2 := by nlinarith
  have rest : IPTCost.denseGcdCount (d+1)+(d+1)+2*d*(d+1)+d ≤ 42*d^2 := by
    unfold IPTCost.denseGcdCount
    nlinarith
  have pos := Nat.mul_le_mul_left (42*d^2) (show 1 ≤ n by omega)
  calc
    _  ≤  n*(5*d^2)+42*d^2 := by
      unfold traceTrialBudget
      have scaled := Nat.mul_le_mul_left n trace
      omega
    _  ≤  n*(5*d^2)+42*d^2*n := by simpa using Nat.add_le_add_left pos (n*(5*d^2))
    _ = _ := by ring

structure TraceTrialResult {F : Type*} [Field F] (s z : State F)
    (ret d n : ℕ) (f h : F[X]) : Prop where
  pc : z.pc=ret
  live : z.status=.running
  leftMono : h.Monic
  rightMono : (f/h).Monic
  product : h*(f/h)=f
  leftDegree : z.naturals 8=h.natDegree
  rightDegree : (f/h).natDegree=d-h.natDegree
  leftCoefficients : ∀ i < d+1, z.fields i=h.coeff i
  rightCoefficients : ∀ i < d+1-h.natDegree, z.fields (10*d+2+(h.natDegree+i))=(f/h).coeff i
  charge : z.fieldOps ≤ s.fieldOps+traceTrialBudget d n
  space : z.fieldSpace ≤ max s.fieldSpace (11*d+4)
  nats : ∀ r, 132 ≤ r → z.naturals r=s.naturals r
  frame : ∀ x, 11*d+4 ≤ x → z.fields x=s.fields x

private theorem traceTrial_trace_get {code : Program} {entry ret : ℕ}
    (fetch : ∀ j < 195, code[entry+j]?=(traceTrialCode entry ret)[j]?) :
    ∀ j < 62, code[entry+j]?=(traceLoopCode entry)[j]? := by
  intro j hj
  rw [fetch j (by omega)]
  simp only [traceTrialCode,List.append_assoc]
  rw [List.getElem?_append_left (by rwa [traceLoopCode_length])]

private theorem traceTrial_gcd_get {code : Program} {entry ret : ℕ}
    (fetch : ∀ j < 195, code[entry+j]?=(traceTrialCode entry ret)[j]?) :
    ∀ j < 93, code[(entry+62)+j]?=(traceGcdCode (entry+62))[j]? := by
  intro j hj
  rw [Nat.add_assoc,fetch (62+j) (by omega)]
  simp only [traceTrialCode,List.append_assoc]
  rw [List.getElem?_append_right (by rw [traceLoopCode_length]; omega),traceLoopCode_length,
    Nat.add_sub_cancel_left,List.getElem?_append_left (by rwa [traceGcdCode_length])]

private theorem traceTrial_div_get {code : Program} {entry ret : ℕ}
    (fetch : ∀ j < 195, code[entry+j]?=(traceTrialCode entry ret)[j]?) :
    ∀ j < 40, code[(entry+155)+j]?=(traceDivideCode (entry+155) ret)[j]? := by
  intro j hj
  have left : (traceLoopCode entry++traceGcdCode (entry+62)).length=155 := by
    simp [traceLoopCode_length,traceGcdCode_length]
  rw [Nat.add_assoc,fetch (155+j) (by omega),traceTrialCode,
    List.getElem?_append_right (by omega),left,Nat.add_sub_cancel_left]

set_option maxHeartbeats 1100000 in
theorem traceTrial_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (charTwo : ringChar F=2) (code : Program) (input : Input F)
    (t entry ret d w k : ℕ) (f a : F[X])
    (fetch : ∀ j < 195, code[entry+j]?=(traceTrialCode entry ret)[j]?)
    (pc : (run code input t).pc=entry) (live : (run code input t).status=.running)
    (ports : TracePorts (run code input t) d) (mem : TraceMemory (run code input t) d f a 0)
    (count : (run code input t).naturals 131=w*k)
    (mono : f.Monic) (degree : f.natDegree=d) (hd : 0 < d) (small : a.natDegree < d) :
    let h := monicGCD ((binaryTracePolynomial w k).comp a) f
    ∃ fuel, TraceTrialResult (run code input t) (run code input (t+fuel)) ret d (w*k) f h := by
  let n := w*k
  let trace := traceResidue f a n
  let tFirst := t+traceLoopFuel d n
  let first := run code input tFirst
  have traced := traceLoop_correct code input t entry d n f a (traceTrial_trace_get fetch)
    pc live ports mem count mono degree hd small
  obtain ⟨gFuel,gcd⟩ := traceGcd_correct code input tFirst (entry+62) d f trace
    (traceTrial_gcd_get fetch) traced.pc traced.live traced.ports traced.contents.modulus traced.contents.trace
    mono degree hd (traceResidue_degree f a d mono degree hd small n)
  let tPacked := tFirst+gFuel
  let packed := run code input tPacked
  have gPorts : TracePorts packed d := traced.ports.congr (fun r hr ↦ gcd.nats r (by simp at hr; omega))
  have divided := traceDivide_correct code input tPacked (entry+155) ret d f trace
    (traceTrial_div_get fetch) (gcd.pc.trans (by omega)) gcd.live gPorts
    gcd.gcdWidth gcd.gcdCoefficients gcd.gcdFits gcd.saved mono degree
  let factor := monicGCD trace f
  let e := factor.natDegree
  let dFuel := ANTLocal.Ch20.DistinctDegree.normalizePackedFuel (e+1)+13+
    ANTLocal.Ch20.DistinctDegree.Quotient.quotientFuel e (d+1)
  let last := run code input (tPacked+dFuel)
  have same : factor=monicGCD ((binaryTracePolynomial w k).comp a) f :=
    traceResidue_monicGCD charTwo f a w k
  have leD : e ≤ d := by
    have hn : factor∣f := (traceSplit_normalizes trace f mono.ne_zero).2.2
    exact (natDegree_le_of_dvd hn mono.ne_zero).trans_eq degree
  have result : TraceTrialResult (run code input t) last ret d n f factor := by
    refine ⟨divided.pc,divided.live,divided.leftMono,divided.rightMono,divided.product,
      divided.leftDegree,divided.rightDegree,divided.leftCoefficients,divided.rightCoefficients,?_,?_,?_,?_⟩
    · rw [divided.charge]
      change (run code input tPacked).fieldOps+(e+1)+2*e*(d+1-e) ≤
        (run code input t).fieldOps+traceTrialBudget d n
      have op : (run code input tPacked).fieldOps ≤
          first.fieldOps+IPTCost.denseGcdCount (d+1) := gcd.charge
      have prev : first.fieldOps=(run code input t).fieldOps+n*(4*d*d+d) := traced.charge
      have mul : 2*e*(d+1-e) ≤ 2*d*(d+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 leD) (Nat.sub_le _ _)
      unfold traceTrialBudget
      omega
    · refine divided.space.trans (max_le ?_ (le_max_right _ _))
      refine gcd.space.trans (max_le ?_ (by omega))
      exact traced.space.trans (max_le (le_max_left _ _) (by omega))
    · intro r hr
      exact (divided.nats _ (by omega) (by omega)).trans
        ((gcd.nats _ (by omega)).trans (traced.nats _ (by omega) (by omega) (by omega)))
    · intro x hx
      exact (divided.frame _ hx).trans ((gcd.frame _ (by omega)).trans (traced.frame _ (by omega)))
  refine ⟨traceLoopFuel d n+gFuel+dFuel,?_⟩
  have clock : t+(traceLoopFuel d n+gFuel+dFuel)=tPacked+dFuel := by dsimp [tPacked,tFirst]; omega
  rw [clock,←same]
  exact result

end ANTLocal.Ch20.EDFMachine
end



-- TrialRandom
@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch20.Proposal.RIP

/-- Apply the physical trace and split routine to a state obtained after the
sampling window. The deterministic continuation takes no further draws. -/
theorem traceTrial_afterSample {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (charTwo : ringChar F=2) (code : RandomFieldRAM.Program) (s : State F)
    (draws entry ret d w k : ℕ) (f a : F[X])
    (safe : PositiveTape (RandomFieldRAM.deterministicCode code))
    (entryPos : 0 < entry)
    (fetch : ∀ j < 195, code[entry+j]? = ((traceTrialCode entry ret)[j]?).map RandomFieldRAM.Instr.deterministic)
    (pc : s.pc=entry) (live : s.status=.running) (memory : FiniteMemory s)
    (ports : TracePorts s d) (mem : TraceMemory s d f a 0)
    (count : s.naturals 131=w*k)
    (mono : f.Monic) (degree : f.natDegree=d) (hd : 0 < d) (small : a.natDegree < d) :
    let h := monicGCD ((binaryTracePolynomial w k).comp a) f
    ∃ fuel z, advance code fuel (PMF.pure (s,draws))=PMF.pure (z,draws) ∧
      TraceTrialResult s z ret d (w*k) f h := by
  let det := RandomFieldRAM.deterministicCode code
  let tape := shadowTape det s.pc
  obtain ⟨N,natZero⟩ := memory.naturals
  let inp := shadowInput s N
  have seed : run tape inp 1={s with fieldOps:=0} :=
    shadow_seed det s N live natZero memory.fields
  have get : ∀ j < 195, tape[entry+j]?=(traceTrialCode entry ret)[j]? := by
    intro j hj
    rw [show tape[entry+j]?=det[entry+j]? from shadowTape_fetch det s.pc _ (by omega)]
    simp only [det,RandomFieldRAM.deterministicCode,List.getElem?_map,fetch j hj,Option.map_map]
    cases (traceTrialCode entry ret)[j]? <;> rfl
  obtain ⟨fuel,out⟩ := traceTrial_correct charTwo tape inp 1 entry ret d w k f a get
    (by rw [seed]; exact pc) (by rw [seed]; exact live)
    (by rw [seed]; exact ⟨ports.width,ports.sample,ports.square,ports.trace,ports.one,ports.temp,ports.zero⟩)
    (by rw [seed]; exact ⟨mem.modulus,mem.sample,mem.trace,mem.workZero⟩)
    (by rw [seed]; exact count) mono degree hd small
  let z := run tape inp (1+fuel)
  have eq := advance_of_shadow code s N draws fuel safe (by rw [pc]; exact entryPos) live natZero memory.fields out.live
  refine ⟨fuel,withPriorCharge s.fieldOps z,eq,?_⟩
  refine ⟨out.pc,out.live,out.leftMono,out.rightMono,out.product,out.leftDegree,out.rightDegree,
    out.leftCoefficients,out.rightCoefficients,?_,?_,?_,?_⟩
  · have bound := out.charge
    rw [seed] at bound
    change z.fieldOps ≤ 0+traceTrialBudget d (w*k) at bound
    change z.fieldOps+s.fieldOps ≤ s.fieldOps+traceTrialBudget d (w*k)
    omega
  · have b := out.space
    rw [seed] at b
    exact b
  · intro r hr
    have eq := out.nats r hr
    rw [seed] at eq
    exact eq
  · intro i hi
    have eq := out.frame i hi
    rw [seed] at eq
    exact eq

end ANTLocal.Ch20.EDFMachine
end
