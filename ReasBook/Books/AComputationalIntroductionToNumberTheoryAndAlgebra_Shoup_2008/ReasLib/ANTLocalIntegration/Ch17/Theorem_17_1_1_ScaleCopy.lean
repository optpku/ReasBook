/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_1

@[expose] public section

namespace ANTLocal.Ch17.UnitDivisionMachine

open ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

/-- Scaled bank copy.  Register 53 contains the physical address of the
multiplier cell and is never modified by the instruction bank. -/
def scaleCopyCode (entry : ℕ) : Program :=
  [.natConst 54 1, .natConst 55 0,
   .branchNatEq 51 55 (entry + 8) (entry + 3), .fieldMul 50 49 53,
   .natAdd 49 49 54, .natAdd 50 50 54, .natSub 51 51 54, .jump (entry + 2)]

private structure ScaleCopyAt {F : Type*} (s : State F)
    (entry src dst n : ℕ) : Prop where
  pc : s.pc = entry + 2
  status : s.status = .running
  source : s.naturals 49 = src
  destination : s.naturals 50 = dst
  left : s.naturals 51 = n
  one : s.naturals 54 = 1
  zero : s.naturals 55 = 0

private theorem scaleCopyNaturalFrame_trans {F : Type*} {s t z : State F}
    (h : copyNaturalFrame s t) (j : copyNaturalFrame t z) :
    copyNaturalFrame s z :=
  fun i a b c d e => (j i a b c d e).trans (h i a b c d e)

variable {F : Type*} [Ring F] {code : Program} {input : Input F} {entry : ℕ}

private theorem scaleCopy_start
    (fetch : ∀ j < 8, code[entry + j]? = (scaleCopyCode entry)[j]?)
    (time src dst n : ℕ)
    (pc : (run code input time).pc = entry)
    (hs : (run code input time).status = .running)
    (s49 : (run code input time).naturals 49 = src)
    (s50 : (run code input time).naturals 50 = dst)
    (s51 : (run code input time).naturals 51 = n) :
    let s := run code input time
    let z := run code input (time + 2)
    ScaleCopyAt z entry src dst n ∧ z.fields = s.fields ∧
      z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace ∧
      copyNaturalFrame s z := by
  have h0 : code[entry]? = some (.natConst 54 1) := by
    simpa [scaleCopyCode] using fetch 0 (by decide)
  have h1 : code[entry + 1]? = some (.natConst 55 0) := fetch 1 (by decide)
  simp only [run]
  simp [step, pc, hs, h0, h1, nextNat, ScaleCopyAt, s49, s50, s51,
    copyNaturalFrame, Nat.add_assoc]
  refine ⟨⟨rfl, rfl, s49, s50, s51, rfl, rfl⟩, ?_⟩
  intro i _ _ _ h54 h55
  simp only [Function.update_of_ne h54, Function.update_of_ne h55]

private theorem scaleCopy_step
    (fetch : ∀ j < 8, code[entry + j]? = (scaleCopyCode entry)[j]?)
    (time src dst C n : ℕ)
    (factor : (run code input time).naturals 53 = C)
    (atHead : ScaleCopyAt (run code input time) entry src dst (n + 1)) :
    let s := run code input time
    let z := run code input (time + 6)
    ScaleCopyAt z entry (src + 1) (dst + 1) n ∧
      z.fields = Function.update s.fields dst (s.fields src * s.fields C) ∧
      z.fieldOps = s.fieldOps + 1 ∧
      z.fieldSpace = max (max s.fieldSpace (dst + 1)) (max (src + 1) (C + 1)) ∧
      copyNaturalFrame s z := by
  obtain ⟨hp, hs, h49, h50, h51, h54, h55⟩ := atHead
  have pc2 : code[entry + 2]? =
      some (.branchNatEq 51 55 (entry + 8) (entry + 3)) := fetch 2 (by decide)
  have pc3 : code[entry + 3]? = some (.fieldMul 50 49 53) := fetch 3 (by decide)
  have pc4 : code[entry + 4]? = some (.natAdd 49 49 54) := fetch 4 (by decide)
  have pc5 : code[entry + 5]? = some (.natAdd 50 50 54) := fetch 5 (by decide)
  have pc6 : code[entry + 6]? = some (.natSub 51 51 54) := fetch 6 (by decide)
  have pc7 : code[entry + 7]? = some (.jump (entry + 2)) := fetch 7 (by decide)
  simp only [run]
  simp [step, hp, hs, pc2, pc3, pc4, pc5, pc6, pc7, h49, h50, h51, factor, h54, h55,
    nextNat, nextField, touch, ScaleCopyAt, Nat.add_assoc, Nat.max_assoc,
    copyNaturalFrame]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, h54, h55⟩, ?_⟩
  intro i a b c _ _
  simp only [Function.update_of_ne a, Function.update_of_ne b,
    Function.update_of_ne c]

private theorem scaleCopy_finish
    (fetch : ∀ j < 8, code[entry + j]? = (scaleCopyCode entry)[j]?)
    (time src dst : ℕ)
    (atHead : ScaleCopyAt (run code input time) entry src dst 0) :
    let s := run code input time
    let z := run code input (time + 1)
    z.pc = entry + 8 ∧ z.status = .running ∧ z.fields = s.fields ∧
      z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace ∧
      copyNaturalFrame s z := by
  obtain ⟨hp, hs, _, _, hz, _, h55⟩ := atHead
  have e : code[entry + 2]? =
      some (.branchNatEq 51 55 (entry + 8) (entry + 3)) := fetch 2 (by decide)
  simp [run, step, hp, hs, e, hz, h55, copyNaturalFrame]

/-- Copy `n` cells while multiplying every value by the original contents of
physical cell `C`.  The source bank and the factor cell are preserved. -/
theorem scaleCopy_correct
    (fetch : ∀ j < 8, code[entry + j]? = (scaleCopyCode entry)[j]?)
    (time src dst C n : ℕ)
    (disjoint : src + n ≤ dst ∨ dst + n ≤ src)
    (cOut : C < dst ∨ dst + n ≤ C)
    (pc : (run code input time).pc = entry)
    (hs : (run code input time).status = .running)
    (r49 : (run code input time).naturals 49 = src)
    (r50 : (run code input time).naturals 50 = dst)
    (r51 : (run code input time).naturals 51 = n)
    (r53 : (run code input time).naturals 53 = C) :
    let s := run code input time
    let z := run code input (time + 2 + 6 * n + 1)
    z.pc = entry + 8 ∧ z.status = .running ∧
      z.fieldOps = s.fieldOps + n ∧
      z.fieldSpace ≤ max s.fieldSpace (max (src + n) (max (dst + n) (C + 1))) ∧
      copyNaturalFrame s z ∧
      (∀ i < n, z.fields (dst + i) = s.fields (src + i) * s.fields C) ∧
      z.fields C = s.fields C ∧
      (∀ i < n, z.fields (src + i) = s.fields (src + i)) ∧
      (∀ i, (i < dst ∨ dst + n ≤ i) → z.fields i = s.fields i) := by
  let a := run code input time
  let cap := max a.fieldSpace (max (src + n) (max (dst + n) (C + 1)))
  obtain ⟨start, hF, hOps, hS, hN⟩ :=
    scaleCopy_start fetch time src dst n pc hs r49 r50 r51
  have loop (i : ℕ) (hi : i ≤ n) :
      let w := run code input (time + 2 + 6 * i)
      ScaleCopyAt w entry (src + i) (dst + i) (n - i) ∧
        w.fieldOps = a.fieldOps + i ∧ w.fieldSpace ≤ cap ∧
        copyNaturalFrame a w ∧
        (∀ j < i, w.fields (dst + j) = a.fields (src + j) * a.fields C) ∧
        (∀ j, (j < dst ∨ dst + i ≤ j) → w.fields j = a.fields j) := by
    induction i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
      refine ⟨start, by simpa using hOps, hS ▸ le_max_left _ _, hN,
        fun j hj => (Nat.not_lt_zero _ hj).elim,
        fun j _ => congrFun hF j⟩
    | succ i ih =>
      obtain ⟨ready, ops, room, frame, done, untouched⟩ := ih (by omega)
      have steps : n - i = (n - (i + 1)) + 1 := by omega
      rw [steps] at ready
      obtain ⟨next, fields, ops', space, frame'⟩ :=
        scaleCopy_step fetch (time + 2 + 6 * i) (src + i) (dst + i) C
          (n - (i + 1)) ((frame 53 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r53) ready
      have clock : time + 2 + 6 * (i + 1) = time + 2 + 6 * i + 6 := by omega
      dsimp only
      rw [clock]
      refine ⟨by simpa only [Nat.add_assoc] using next, ?_, ?_,
        scaleCopyNaturalFrame_trans frame frame', ?_, ?_⟩
      · rw [ops', ops]
        omega
      · rw [space]
        have hd : dst + i + 1 ≤ cap :=
          (show dst + i + 1 ≤ dst + n by omega).trans
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        have hr : src + i + 1 ≤ cap :=
          (show src + i + 1 ≤ src + n by omega).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        have hc : C + 1 ≤ cap :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact max_le (max_le room hd) (max_le hr hc)
      · intro j hj
        by_cases e : j = i
        · subst j
          rw [fields, Function.update_self, untouched _ (by omega),
            untouched C (by omega)]
        · rw [fields, Function.update_of_ne (by omega), done j (by omega)]
      · intro j hj
        rw [fields, Function.update_of_ne (by omega), untouched j (by omega)]
  obtain ⟨ready, ops, room, frame, done, untouched⟩ := loop n le_rfl
  simp only [Nat.sub_self] at ready
  obtain ⟨out, st, f, ops', space, frame'⟩ :=
    scaleCopy_finish fetch (time + 2 + 6 * n) (src + n) (dst + n) ready
  refine ⟨out, st, ops'.trans ops, space ▸ room,
    scaleCopyNaturalFrame_trans frame frame', ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [f, done i hi]
  · rw [f, untouched C (by omega)]
  · intro i hi
    rw [f, untouched (src + i) (by omega)]
  · intro i hi
    rw [f, untouched i hi]

end ANTLocal.Ch17.UnitDivisionMachine
