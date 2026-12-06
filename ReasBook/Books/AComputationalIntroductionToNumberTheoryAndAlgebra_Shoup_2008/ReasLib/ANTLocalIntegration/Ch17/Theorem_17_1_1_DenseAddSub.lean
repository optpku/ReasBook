/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_AddSubPorts
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic

@[expose] public section

open Polynomial
open ANTLocal.Computation
open ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17

/-- In-place coefficientwise addition/subtraction. Registers 11--20 are
respectively m,n,w,i,sentinel,one,left,right,destination,zero. -/
def AddSub.program (op : AddSub) : Program :=
  [ .natConst 20 0,
    .natAdd 11 0 20,
    .natAdd 12 1 20,
    .natAdd 13 11 12,
    .natConst 14 0,
    .natAdd 15 13 20,
    .natConst 16 1,
    .branchNatLt 14 13 8 21,
    .branchNatLt 14 11 9 11,
    .natAdd 17 14 20,
    .jump 13,
    .natAdd 17 15 20,
    .jump 13,
    .branchNatLt 14 12 14 16,
    .natAdd 18 11 14,
    .jump 18,
    .natAdd 18 15 20,
    .jump 18 ] ++
  op.tape 14 17 18 ++
  [ .natAdd 14 14 16,
    .jump 7,
    .natAdd 1 13 20,
    .natConst 0 0,
    .halt ]

private theorem AddSub.fetch0 (op) : (AddSub.program op)[0]? = some (.natConst 20 0) := rfl
private theorem AddSub.fetch1 (op) : (AddSub.program op)[1]? = some (.natAdd 11 0 20) := rfl
private theorem AddSub.fetch2 (op) : (AddSub.program op)[2]? = some (.natAdd 12 1 20) := rfl
private theorem AddSub.fetch3 (op) : (AddSub.program op)[3]? = some (.natAdd 13 11 12) := rfl
private theorem AddSub.fetch4 (op) : (AddSub.program op)[4]? = some (.natConst 14 0) := rfl
private theorem AddSub.fetch5 (op) : (AddSub.program op)[5]? = some (.natAdd 15 13 20) := rfl
private theorem AddSub.fetch6 (op) : (AddSub.program op)[6]? = some (.natConst 16 1) := rfl
private theorem AddSub.fetch7 (op) :
    (AddSub.program op)[7]? = some (.branchNatLt 14 13 8 21) := rfl
private theorem AddSub.fetch8 (op) :
    (AddSub.program op)[8]? = some (.branchNatLt 14 11 9 11) := rfl
private theorem AddSub.fetch9 (op) : (AddSub.program op)[9]? = some (.natAdd 17 14 20) := rfl
private theorem AddSub.fetch10 (op) : (AddSub.program op)[10]? = some (.jump 13) := rfl
private theorem AddSub.fetch11 (op) : (AddSub.program op)[11]? = some (.natAdd 17 15 20) := rfl
private theorem AddSub.fetch12 (op) : (AddSub.program op)[12]? = some (.jump 13) := rfl
private theorem AddSub.fetch13 (op) :
    (AddSub.program op)[13]? = some (.branchNatLt 14 12 14 16) := rfl
private theorem AddSub.fetch14 (op) : (AddSub.program op)[14]? = some (.natAdd 18 11 14) := rfl
private theorem AddSub.fetch15 (op) : (AddSub.program op)[15]? = some (.jump 18) := rfl
private theorem AddSub.fetch16 (op) : (AddSub.program op)[16]? = some (.natAdd 18 15 20) := rfl
private theorem AddSub.fetch17 (op) : (AddSub.program op)[17]? = some (.jump 18) := rfl
private theorem AddSub.fetch19 (op) : (AddSub.program op)[19]? = some (.natAdd 14 14 16) := rfl
private theorem AddSub.fetch20 (op) : (AddSub.program op)[20]? = some (.jump 7) := rfl
private theorem AddSub.fetch21 (op) : (AddSub.program op)[21]? = some (.natAdd 1 13 20) := rfl
private theorem AddSub.fetch22 (op) : (AddSub.program op)[22]? = some (.natConst 0 0) := rfl
private theorem AddSub.fetch23 (op) : (AddSub.program op)[23]? = some .halt := rfl

private theorem AddSub.fetch18_add :
    (AddSub.program .add)[18]? = some (.fieldAdd 14 17 18) := rfl
private theorem AddSub.fetch18_sub :
    (AddSub.program .sub)[18]? = some (.fieldSub 14 17 18) := rfl

attribute [local irreducible] run

private theorem addSub_setup {R : Type*} [Ring R]
    (op : AddSub) (input : Input R) (m n : ℕ)
    (hnats : input.naturals = [m,n]) :
    let s := run (AddSub.program op) input 7
    s.pc = 7 ∧ s.status = .running ∧
    s.naturals 11 = m ∧ s.naturals 12 = n ∧
    s.naturals 13 = m+n ∧ s.naturals 14 = 0 ∧
    s.naturals 15 = m+n ∧ s.naturals 16 = 1 ∧
    s.naturals 20 = 0 ∧ s.fields = (initial input).fields ∧
    s.fieldSpace = input.fields.length ∧ s.fieldOps = 0 := by
  simp [run, step, initial, nextNat, hnats,
    AddSub.fetch0, AddSub.fetch1, AddSub.fetch2, AddSub.fetch3,
    AddSub.fetch4, AddSub.fetch5, AddSub.fetch6]

/-- Instructions 8--12 form a three-clock branch/assignment/jump block. -/
private theorem addSub_leftBlock {R : Type*} [Ring R]
    (op : AddSub) (input : Input R) (t : ℕ) (s : State R)
    (hs : run (AddSub.program op) input t = s)
    (hpc : s.pc = 8) (hlive : s.status = .running)
    (hz : s.naturals 20 = 0) :
    let z := run (AddSub.program op) input (t+3)
    z.pc = 13 ∧ z.status = .running ∧
    z.naturals 17 =
      (if s.naturals 14 < s.naturals 11 then s.naturals 14 else s.naturals 15) ∧
    (∀ j, j ≠ 17 → z.naturals j = s.naturals j) ∧
    z.fields = s.fields ∧ z.fieldOps = s.fieldOps ∧
    z.fieldSpace = s.fieldSpace := by
  classical
  dsimp only
  by_cases h : s.naturals 14 < s.naturals 11
  · have e1 : run (AddSub.program op) input (t+1) = {s with pc := 9} := by
      rw [run, hs]
      simp [step, hpc, hlive, AddSub.fetch8, h]
    have e2 : run (AddSub.program op) input (t+2) =
        nextNat {s with pc := 9} 17 (s.naturals 14+s.naturals 20) := by
      rw [show t+2 = (t+1)+1 by omega, run, e1]
      simp [step, hlive, AddSub.fetch9]
    have e3 : run (AddSub.program op) input (t+3) =
        {(nextNat {s with pc := 9} 17 (s.naturals 14+s.naturals 20)) with
          pc := 13} := by
      rw [show t+3 = (t+2)+1 by omega, run, e2]
      simp [step, hlive, nextNat, AddSub.fetch10]
    rw [e3]
    simp [nextNat, hz, h, hlive]
    intro j hj
    exact Function.update_of_ne hj _ _
  · have e1 : run (AddSub.program op) input (t+1) = {s with pc := 11} := by
      rw [run, hs]
      simp [step, hpc, hlive, AddSub.fetch8, h]
    have e2 : run (AddSub.program op) input (t+2) =
        nextNat {s with pc := 11} 17 (s.naturals 15+s.naturals 20) := by
      rw [show t+2 = (t+1)+1 by omega, run, e1]
      simp [step, hlive, AddSub.fetch11]
    have e3 : run (AddSub.program op) input (t+3) =
        {(nextNat {s with pc := 11} 17 (s.naturals 15+s.naturals 20)) with
          pc := 13} := by
      rw [show t+3 = (t+2)+1 by omega, run, e2]
      simp [step, hlive, nextNat, AddSub.fetch12]
    rw [e3]
    simp [nextNat, hz, h, hlive]
    intro j hj
    exact Function.update_of_ne hj _ _

/-- Instructions 13--17 form the second three-clock branch block. -/
private theorem addSub_rightBlock {R : Type*} [Ring R]
    (op : AddSub) (input : Input R) (t : ℕ) (s : State R)
    (hs : run (AddSub.program op) input t = s)
    (hpc : s.pc = 13) (hlive : s.status = .running)
    (hz : s.naturals 20 = 0) :
    let z := run (AddSub.program op) input (t+3)
    z.pc = 18 ∧ z.status = .running ∧
    z.naturals 18 =
      (if s.naturals 14 < s.naturals 12 then
        s.naturals 11+s.naturals 14
      else s.naturals 15+s.naturals 20) ∧
    (∀ j, j ≠ 18 → z.naturals j = s.naturals j) ∧
    z.fields = s.fields ∧ z.fieldOps = s.fieldOps ∧
    z.fieldSpace = s.fieldSpace := by
  classical
  dsimp only
  by_cases h : s.naturals 14 < s.naturals 12
  · have e1 : run (AddSub.program op) input (t+1) = {s with pc := 14} := by
      rw [run, hs]
      simp [step, hpc, hlive, AddSub.fetch13, h]
    have e2 : run (AddSub.program op) input (t+2) =
        nextNat {s with pc := 14} 18 (s.naturals 11+s.naturals 14) := by
      rw [show t+2 = (t+1)+1 by omega, run, e1]
      simp [step, hlive, AddSub.fetch14]
    have e3 : run (AddSub.program op) input (t+3) =
        {(nextNat {s with pc := 14} 18 (s.naturals 11+s.naturals 14)) with
          pc := 18} := by
      rw [show t+3 = (t+2)+1 by omega, run, e2]
      simp [step, hlive, nextNat, AddSub.fetch15]
    rw [e3]
    simp [nextNat, h, hlive]
    intro j hj
    exact Function.update_of_ne hj _ _
  · have e1 : run (AddSub.program op) input (t+1) = {s with pc := 16} := by
      rw [run, hs]
      simp [step, hpc, hlive, AddSub.fetch13, h]
    have e2 : run (AddSub.program op) input (t+2) =
        nextNat {s with pc := 16} 18 (s.naturals 15+s.naturals 20) := by
      rw [show t+2 = (t+1)+1 by omega, run, e1]
      simp [step, hlive, AddSub.fetch16]
    have e3 : run (AddSub.program op) input (t+3) =
        {(nextNat {s with pc := 16} 18 (s.naturals 15+s.naturals 20)) with
          pc := 18} := by
      rw [show t+3 = (t+2)+1 by omega, run, e2]
      simp [step, hlive, nextNat, AddSub.fetch17]
    rw [e3]
    simp [nextNat, h, hlive]
    intro j hj
    exact Function.update_of_ne hj _ _

/-- One ten-clock iteration, including all four jumps/branches after loop
entry. The only field write is cell `k`. -/
private theorem addSub_iteration {R : Type*} [Ring R]
    (op : AddSub) (input : Input R) (time m n w k : ℕ)
    (hpc : (run (AddSub.program op) input time).pc = 7)
    (hlive : (run (AddSub.program op) input time).status = .running)
    (hm : (run (AddSub.program op) input time).naturals 11 = m)
    (hn : (run (AddSub.program op) input time).naturals 12 = n)
    (hw : (run (AddSub.program op) input time).naturals 13 = w)
    (hi : (run (AddSub.program op) input time).naturals 14 = k)
    (hs : (run (AddSub.program op) input time).naturals 15 = w)
    (ho : (run (AddSub.program op) input time).naturals 16 = 1)
    (hz : (run (AddSub.program op) input time).naturals 20 = 0)
    (hkw : k < w) :
    let s := run (AddSub.program op) input time
    let z := run (AddSub.program op) input (time+10)
    z.pc = 7 ∧ z.status = .running ∧
    z.naturals 11 = m ∧ z.naturals 12 = n ∧
    z.naturals 13 = w ∧ z.naturals 14 = k+1 ∧
    z.naturals 15 = w ∧ z.naturals 16 = 1 ∧ z.naturals 20 = 0 ∧
    z.fields k = op.value
      (s.fields (if k < m then k else w))
      (s.fields (if k < n then m+k else w)) ∧
    (∀ j, j ≠ k → z.fields j = s.fields j) ∧
    z.fieldOps = s.fieldOps+1 ∧
    z.fieldSpace =
      max (max s.fieldSpace (k+1))
        (max ((if k < m then k else w)+1)
          ((if k < n then m+k else w)+1)) := by
  classical
  dsimp only
  let s0 := run (AddSub.program op) input time
  have e1 : run (AddSub.program op) input (time+1) = {s0 with pc := 8} := by
    rw [run]
    simp [step, s0, hpc, hlive, hi, hw, hkw, AddSub.fetch7]
  let s1 := run (AddSub.program op) input (time+1)
  have pc1 : s1.pc = 8 := by rw [show s1 = {s0 with pc := 8} from e1]
  have live1 : s1.status = .running := by
    rw [show s1 = {s0 with pc := 8} from e1]
    exact hlive
  have zero1 : s1.naturals 20 = 0 := by
    rw [show s1 = {s0 with pc := 8} from e1]
    exact hz
  obtain ⟨lpc, llive, l17, lframe, lfields, lops, lspace⟩ :=
    addSub_leftBlock op input (time+1) s1 rfl pc1 live1 zero1
  let s4 := run (AddSub.program op) input (time+1+3)
  have lnat : ∀ j, j ≠ 17 → s4.naturals j = s0.naturals j := by
    intro j hj
    rw [lframe j hj]
    change s1.naturals j = s0.naturals j
    rw [show s1 = {s0 with pc := 8} from e1]
  have zero4 : s4.naturals 20 = 0 := by rw [lnat 20 (by omega), hz]
  obtain ⟨rpc, rlive, r18, rframe, rfields, rops, rspace⟩ :=
    addSub_rightBlock op input (time+1+3) s4 rfl lpc llive zero4
  let s7 := run (AddSub.program op) input (time+1+3+3)
  change s7.pc = 18 at rpc
  change s7.status = .running at rlive
  have snat : ∀ j, j ≠ 17 → j ≠ 18 → s7.naturals j = s0.naturals j := by
    intro j hj17 hj18
    rw [rframe j hj18, lnat j hj17]
  change s0.naturals 11 = m at hm
  change s0.naturals 12 = n at hn
  change s0.naturals 13 = w at hw
  change s0.naturals 14 = k at hi
  change s0.naturals 15 = w at hs
  change s0.naturals 16 = 1 at ho
  change s0.naturals 20 = 0 at hz
  have a17 : s4.naturals 17 = if k < m then k else w := by
    rw [l17]
    change (if s1.naturals 14 < s1.naturals 11 then
      s1.naturals 14 else s1.naturals 15) = _
    rw [show s1 = {s0 with pc := 8} from e1]
    change (if s0.naturals 14 < s0.naturals 11 then
      s0.naturals 14 else s0.naturals 15) = _
    rw [hi, hm, hs]
  have v17 : s7.naturals 17 = if k < m then k else w := by
    rw [rframe 17 (by omega), a17]
  have v18 : s7.naturals 18 = if k < n then m+k else w := by
    rw [r18]
    simp [lnat 11 (by omega), lnat 12 (by omega), lnat 14 (by omega),
      lnat 15 (by omega), lnat 20 (by omega), hm, hn, hi, hs, hz]
  have v14 : s7.naturals 14 = k := by
    rw [snat 14 (by omega) (by omega), hi]
  have v16 : s7.naturals 16 = 1 := by
    rw [snat 16 (by omega) (by omega), ho]
  have fields7 : s7.fields = s0.fields := by
    rw [rfields, lfields]
    change s1.fields = s0.fields
    rw [show s1 = {s0 with pc := 8} from e1]
  have ops7 : s7.fieldOps = s0.fieldOps := by
    rw [rops, lops]
    change s1.fieldOps = s0.fieldOps
    rw [show s1 = {s0 with pc := 8} from e1]
  have space7 : s7.fieldSpace = s0.fieldSpace := by
    rw [rspace, lspace]
    change s1.fieldSpace = s0.fieldSpace
    rw [show s1 = {s0 with pc := 8} from e1]
  have e8 : run (AddSub.program op) input (time+8) =
      nextField s7 (s7.naturals 14)
        (op.value (s7.fields (s7.naturals 17)) (s7.fields (s7.naturals 18)))
        [s7.naturals 17,s7.naturals 18] 1 := by
    rw [show time+8 = (time+1+3+3)+1 by omega, run]
    change step (AddSub.program op) s7 = _
    cases op <;>
      simp [step, rpc, rlive, AddSub.fetch18_add, AddSub.fetch18_sub,
        AddSub.value]
  have e9 : run (AddSub.program op) input (time+9) =
      nextNat (run (AddSub.program op) input (time+8)) 14
        ((run (AddSub.program op) input (time+8)).naturals 14+
         (run (AddSub.program op) input (time+8)).naturals 16) := by
    rw [show time+9 = (time+8)+1 by omega, run, e8]
    simp [step, nextField, touch, rpc, rlive, AddSub.fetch19]
  have e10 : run (AddSub.program op) input (time+10) =
      {(nextNat (run (AddSub.program op) input (time+8)) 14
        ((run (AddSub.program op) input (time+8)).naturals 14+
         (run (AddSub.program op) input (time+8)).naturals 16)) with pc := 7} := by
    rw [show time+10 = (time+9)+1 by omega, run, e9]
    rw [e8]
    simp [step, nextNat, nextField, touch, rpc, rlive, AddSub.fetch20]
  rw [e10, e8]
  simp [nextNat, nextField, touch, v14, v16, v17, v18,
    fields7, ops7, space7, rlive, snat 11 (by omega) (by omega),
    snat 12 (by omega) (by omega), snat 13 (by omega) (by omega),
    snat 15 (by omega) (by omega), snat 20 (by omega) (by omega),
    hm, hn, hw, hs, hz, max_assoc]
  dsimp [s0]
  exact ⟨rfl, fun j hj => Function.update_of_ne hj _ _, rfl, rfl⟩

private def AddSubInvariant {R : Type*} [Ring R]
    (op : AddSub) (base : ℕ → R) (baseOps baseSpace m n w k : ℕ)
    (s : State R) : Prop :=
  s.pc = 7 ∧ s.status = .running ∧
  s.naturals 11 = m ∧ s.naturals 12 = n ∧
  s.naturals 13 = w ∧ s.naturals 14 = k ∧
  s.naturals 15 = w ∧ s.naturals 16 = 1 ∧ s.naturals 20 = 0 ∧
  s.fieldOps = baseOps+k ∧
  s.fieldSpace ≤ max baseSpace (w+1) ∧
  (∀ j, j < k → s.fields j = op.value
    (base (if j < m then j else w))
    (base (if j < n then m+j else w))) ∧
  (∀ j, k ≤ j → s.fields j = base j)

private theorem addSub_loop {R : Type*} [Ring R]
    (op : AddSub) (input : Input R) (time m n w : ℕ)
    (hwdef : w = m+n)
    (hinit : AddSubInvariant op
      (run (AddSub.program op) input time).fields
      (run (AddSub.program op) input time).fieldOps
      (run (AddSub.program op) input time).fieldSpace m n w 0
      (run (AddSub.program op) input time)) :
    ∀ k, k ≤ w →
      AddSubInvariant op
        (run (AddSub.program op) input time).fields
        (run (AddSub.program op) input time).fieldOps
        (run (AddSub.program op) input time).fieldSpace m n w k
        (run (AddSub.program op) input (time+10*k)) := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [AddSubInvariant] using hinit
  | succ k ih =>
      intro hkw
      have hk : k ≤ w := by omega
      have hprev := ih hk
      rcases hprev with ⟨pc,live,rm,rn,rw,ri,rs,ro,rz,ops,space,out,frame⟩
      have hklt : k < w := by omega
      have next := addSub_iteration op input (time+10*k) m n w k
        pc live rm rn rw ri rs ro rz hklt
      rw [show time+10*(k+1) = (time+10*k)+10 by omega]
      rcases next with ⟨pc',live',rm',rn',rw',ri',rs',ro',rz',
        written,other,ops',space'⟩
      refine ⟨pc',live',rm',rn',rw',ri',rs',ro',rz',?_,?_,?_,?_⟩
      · rw [ops', ops]
        omega
      · rw [space']
        refine max_le (max_le space ?_) (max_le ?_ ?_)
        · exact le_trans (by omega) (le_max_right _ _)
        · split_ifs <;> exact le_trans (by omega) (le_max_right _ _)
        · split_ifs <;> exact le_trans (by omega) (le_max_right _ _)
      · intro j hj
        by_cases hjk : j = k
        · subst j
          rw [written,
            frame (if k < m then k else w) (by split_ifs <;> omega),
            frame (if k < n then m+k else w) (by split_ifs <;> omega)]
        · rw [other j hjk, out j (by omega)]
      · intro j hj
        rw [other j (by omega), frame j (by omega)]

private theorem addSub_finish {R : Type*} [Ring R]
    (op : AddSub) (input : Input R) (time w : ℕ)
    (hpc : (run (AddSub.program op) input time).pc = 7)
    (hlive : (run (AddSub.program op) input time).status = .running)
    (hw : (run (AddSub.program op) input time).naturals 13 = w)
    (hi : (run (AddSub.program op) input time).naturals 14 = w)
    (hz : (run (AddSub.program op) input time).naturals 20 = 0) :
    let s := run (AddSub.program op) input time
    let z := run (AddSub.program op) input (time+4)
    z.status = .done ∧
    readOutput z = ⟨[], List.ofFn (fun i : Fin w => s.fields i.val)⟩ ∧
    z.fieldOps = s.fieldOps ∧ z.fieldSpace = max s.fieldSpace w := by
  simp [run, step, nextNat, readOutput,
    AddSub.fetch7, AddSub.fetch21, AddSub.fetch22, AddSub.fetch23,
    hpc, hlive, hw, hi, hz]

private theorem addSub_decode_padded {R : Type*} [Ring R]
    (p : R[X]) (k : ℕ) (hk : p.natDegree < k) :
    polynomialOfList (List.ofFn (fun i : Fin k => p.coeff i.val)) = p := by
  ext j
  rw [polynomialOfList, finsetSum_coeff]
  simp only [List.length_ofFn, coeff_monomial]
  by_cases hj : j < k
  · rw [Finset.sum_eq_single j]
    · simp [List.getElem?_ofFn, hj]
    · intro i _ hi
      simp [hi, ne_comm]
    · simp [hj]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
    intro i hi
    have hji : i ≠ j := by
      have := Finset.mem_range.mp hi
      omega
    simp [hji, ne_comm]

private theorem addSub_executes {R : Type*} [Ring R]
    (op : AddSub) (g h : R[X]) :
    let m := g.natDegree+1
    let n := h.natDegree+1
    let w := m+n
    let input := polynomialInput [] [g,h]
    let s := run (AddSub.program op) input (7+10*w)
    ∃ out : Output R,
      out.naturals = [] ∧
      out.fields = List.ofFn (fun i : Fin w =>
        op.value (g.coeff i.val) (h.coeff i.val)) ∧
      Executes (AddSub.program op) input out (7+10*w+4) w
        (max s.fieldSpace w) ∧
      s.fieldSpace ≤ w+1 := by
  dsimp only
  let m := g.natDegree+1
  let n := h.natDegree+1
  let w := m+n
  let input := polynomialInput [] [g,h]
  have hwdef : w = m+n := rfl
  have fdata : input.fields = polynomialCoefficients g ++ polynomialCoefficients h := by
    simp [input, polynomialInput]
  have len : input.fields.length = w := by
    rw [fdata]
    simp [w,m,n,polynomialCoefficients]
    omega
  have setup := addSub_setup op input m n (by simp [input, polynomialInput, m, n])
  rcases setup with ⟨pc0,live0,rm0,rn0,rw0,ri0,rs0,ro0,rz0,
    fields0,space0,ops0⟩
  have initInv : AddSubInvariant op
      (run (AddSub.program op) input 7).fields
      (run (AddSub.program op) input 7).fieldOps
      (run (AddSub.program op) input 7).fieldSpace m n w 0
      (run (AddSub.program op) input 7) := by
    refine ⟨pc0,live0,rm0,rn0,by simpa [w] using rw0,ri0,
      by simpa [w] using rs0,ro0,rz0,by simp [ops0],?_,?_,?_⟩
    · rw [space0, len]
      exact le_max_left _ _
    · intro j hj
      omega
    · intro j hj
      rfl
  have loops := addSub_loop op input 7 m n w hwdef initInv w (le_refl _)
  rcases loops with ⟨pc,live,rm,rn,rw,ri,rs,ro,rz,ops,space,out,frame⟩
  have read_g (j : ℕ) (hj : j < m) :
      (run (AddSub.program op) input 7).fields j = g.coeff j := by
    rw [fields0]
    change (input.fields[j]?).getD 0 = _
    rw [fdata, List.getElem?_append_left
      (by simpa [m,polynomialCoefficients] using hj)]
    simp only [polynomialCoefficients, List.getElem?_ofFn,
      dif_pos (show j < g.natDegree+1 from hj), Option.getD_some]
  have read_h (j : ℕ) (hj : j < n) :
      (run (AddSub.program op) input 7).fields (m+j) = h.coeff j := by
    rw [fields0]
    change (input.fields[m+j]?).getD 0 = _
    rw [fdata, List.getElem?_append_right (by simp [m,polynomialCoefficients])]
    have hsub : m+j-(polynomialCoefficients g).length = j := by
      simp [m,polynomialCoefficients]
    rw [hsub]
    simp only [polynomialCoefficients, List.getElem?_ofFn,
      dif_pos (show j < h.natDegree+1 from hj), Option.getD_some]
  have read_sentinel :
      (run (AddSub.program op) input 7).fields w = 0 := by
    rw [fields0]
    change (input.fields[w]?).getD 0 = 0
    rw [List.getElem?_eq_none (by omega)]
    rfl
  obtain ⟨done,reading,spent,room⟩ :=
    addSub_finish op input (7+10*w) w pc live rw ri rz
  let outFields : Output R :=
    ⟨[], List.ofFn (fun i : Fin w =>
      op.value (g.coeff i.val) (h.coeff i.val))⟩
  have hread :
      (⟨[], List.ofFn (fun i : Fin w =>
        (run (AddSub.program op) input (7+10*w)).fields i.val)⟩ : Output R) =
      outFields := by
    congr 1
    apply congrArg List.ofFn
    funext j
    rw [out j j.isLt]
    by_cases hjm : j.val < m <;> by_cases hjn : j.val < n
    · simp [hjm, hjn, read_g j.val hjm, read_h j.val hjn]
    · have z : h.coeff j.val = 0 := coeff_eq_zero_of_natDegree_lt (by dsimp [n] at hjn; omega)
      simp [hjm, hjn, read_g j.val hjm, read_sentinel, z]
    · have z : g.coeff j.val = 0 := coeff_eq_zero_of_natDegree_lt (by dsimp [m] at hjm; omega)
      simp [hjm, hjn, read_sentinel, read_h j.val hjn, z]
    · have zg : g.coeff j.val = 0 := coeff_eq_zero_of_natDegree_lt (by dsimp [m] at hjm; omega)
      have zh : h.coeff j.val = 0 := coeff_eq_zero_of_natDegree_lt (by dsimp [n] at hjn; omega)
      simp [hjm, hjn, read_sentinel, zg, zh]
  refine ⟨outFields, rfl, rfl, ?_, space.trans ?_⟩
  · exact ⟨done, reading.trans hread, by rw [spent, ops, ops0, Nat.zero_add], room⟩
  · rw [space0, len]
    exact max_le (Nat.le_succ _) le_rfl

/-- Actual add and subtraction clauses, with one charged operation per output
coefficient and at most `w+1` touched field cells. -/
theorem polynomial_add_sub_has_source_workspace {R : Type*} [CommRing R] :
    ∃ (addCode subCode : Program) (C : ℕ), 0 < C ∧
      ∀ g h : R[X],
        (∃ out : Output R, polynomialOutput out (g+h) ∧
          ComputesWithWorkspace addCode (polynomialInput [] [g,h]) out
            (C*(g.natDegree+h.natDegree+2))
            (C*(g.natDegree+h.natDegree+2))) ∧
        (∃ out : Output R, polynomialOutput out (g-h) ∧
          ComputesWithWorkspace subCode (polynomialInput [] [g,h]) out
            (C*(g.natDegree+h.natDegree+2))
            (C*(g.natDegree+h.natDegree+2))) := by
  refine ⟨AddSub.program .add, AddSub.program .sub, 1, Nat.zero_lt_succ 0, ?_⟩
  intro g h
  have common (op : AddSub) (p : R[X])
      (hcoeff : ∀ i, op.value (g.coeff i) (h.coeff i) = p.coeff i)
      (hdeg : p.natDegree < g.natDegree+h.natDegree+2) :
      ∃ out : Output R, polynomialOutput out p ∧
        ComputesWithWorkspace (AddSub.program op) (polynomialInput [] [g,h]) out
          (g.natDegree+h.natDegree+2) (g.natDegree+h.natDegree+2) := by
    obtain ⟨out, hnats, hfields, exec, space⟩ := addSub_executes op g h
    refine ⟨out, ⟨hnats, ?_⟩, ?_⟩
    · rw [hfields]
      have heq : (fun i : Fin (g.natDegree+1+(h.natDegree+1)) =>
          op.value (g.coeff i.val) (h.coeff i.val)) =
          (fun i => p.coeff i.val) := by
        funext i
        exact hcoeff i.val
      rw [heq]
      exact addSub_decode_padded p _ (by omega)
    · rcases exec with ⟨done,reading,ops,room⟩
      refine ⟨7+10*(g.natDegree+1+(h.natDegree+1))+4,
        g.natDegree+1+(h.natDegree+1), _, ⟨done,reading,ops,room⟩, ?_, ?_⟩
      · omega
      · have hinput : (polynomialInput [] [g,h] : Input R).fields.length =
            g.natDegree+1+(h.natDegree+1) := by
          simp [polynomialInput, polynomialCoefficients]
          omega
        rw [hinput]
        exact max_le (space.trans (by omega)) (by omega)
  constructor
  · simpa only [one_mul] using
      common .add (g+h) (by intro i; simp [AddSub.value])
        (lt_of_le_of_lt (natDegree_add_le g h) (by omega))
  · simpa only [one_mul] using
      common .sub (g-h) (by intro i; simp [AddSub.value])
        (lt_of_le_of_lt (natDegree_sub_le g h) (by omega))

end ANTLocal.Ch17
