/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.NaturalCode
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.FiniteMemory
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPArray
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPDenseFrame
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPStop
import Mathlib.Tactic
@[expose] public section
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

private theorem absorbing (P : FieldRAM.Program) (s : State F) (halt : s.status≠.running) (n : ℕ) :
    (FieldRAM.step P)^[n] s=s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [FieldRAM.step,halt]

/-- A live deterministic projection of a real tape can only have followed
deterministic instructions. It supplies a genuine counted deterministic path. -/
theorem path_of_running (P : Program) (s : State F) (n : ℕ)
    (go : ((FieldRAM.step (RandomFieldRAM.deterministicCode P))^[n] s).status=.running) :
    DetPath P s ((FieldRAM.step (RandomFieldRAM.deterministicCode P))^[n] s) n := by
  let D:=RandomFieldRAM.deterministicCode P
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    change ((FieldRAM.step D)^[n+1] s).status=.running at go
    rw [Function.iterate_succ_apply] at go ⊢
    let a:=FieldRAM.step D s
    have al : a.status=.running := by
      by_contra bad
      change ((FieldRAM.step D)^[n] a).status=.running at go
      rw [absorbing D a bad n] at go
      exact bad go
    have sl : s.status=.running := by
      by_contra bad
      exact bad ((by simpa [a,FieldRAM.step,bad] using al) : s.status=.running)
    cases found : P[s.pc]? with
    | none =>
      have missing : D[s.pc]?=none := by simp [D,RandomFieldRAM.deterministicCode,List.getElem?_map,found]
      simp [a,FieldRAM.step,sl,missing] at al
    | some op =>
      cases op with
      | uniform k =>
        have halt : D[s.pc]?=some .halt := by simp [D,RandomFieldRAM.deterministicCode,List.getElem?_map,found]
        simp [a,FieldRAM.step,sl,halt] at al
      | deterministic op => exact .cons found rfl (ih a go)

theorem placed_code {P : Program} {e : ℕ} {b : FieldRAM.Program} (loc : Placed P e (deterministic b)) :
    ∀ i<b.length, (RandomFieldRAM.deterministicCode P)[e+i]?=b[i]? := by
  intro i hi
  have op := placed_det loc (List.getElem?_eq_getElem hi)
  simp only [List.getElem?_eq_getElem hi]
  exact det_fetch op

/-- Compile-time natural-register writes are below the given bound;
indirect stores would need a separate dynamic proof. -/
def writesBelow (bound : ℕ) : RandomFieldRAM.Instr → Bool
  | .uniform _ => true
  | .deterministic (.natConst d _) | .deterministic (.natAdd d _ _) |
    .deterministic (.natSub d _ _) | .deterministic (.natMul d _ _) |
    .deterministic (.natDiv d _ _) | .deterministic (.natMod d _ _) |
    .deterministic (.natLoad d _) => decide (d<bound)
  | .deterministic (.natStore _ _) => false
  | _ => true

theorem deep_regs {P : Program} {s u : State F} {n bound : ℕ} (path : DetPath P s u n)
    (safe : P.all (writesBelow bound)=true) {k : ℕ} (large : bound≤k) :
    u.naturals k=s.naturals k := by
  induction path with
  | nil => rfl
  | @cons t v z j op fetch tick rest ih =>
    rw [ih,←tick]
    have ok : writesBelow bound (det op)=true := (List.all_eq_true.mp safe) _ (List.mem_of_getElem? fetch)
    by_cases lv : t.status=.running
    · rw [FieldRAM.step,if_neg (not_not_intro lv),det_fetch fetch]
      cases op <;> simp [det,writesBelow,FieldRAM.nextNat,FieldRAM.nextField,FieldRAM.touch] at ok ⊢
      all_goals first | (rw [Function.update_of_ne (by omega)]; done) | (split <;> rfl)
    · simp [FieldRAM.step,lv]

theorem path_memory {P : Program} {s u : State F} {n : ℕ} (path : DetPath P s u n)
    (initial : FiniteMemory s) : FiniteMemory u := by
  induction path with
  | nil => exact initial
  | cons _ tick rest ih => exact ih (tick ▸ initial.step _)

end ANTLocal.Ch18.MPReal
