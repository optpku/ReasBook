/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothPrimeTable
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFInputRelocation
open ANTLocal.IntRAM
open ANT.Ch4.TwoSquaresMachine ANT.Ch4.TwoSquaresMachine.Assembly
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.AdaptiveDivision.StoreSafety
def initialCode := attemptProgram.take 9
private def cap (n t pc : ℕ) := (if pc≤1 then 1 else 2)*(n+256*t)
private def bounded (n : ℕ) (m : Memory) := ∀ j, (m j).natAbs≤n

private theorem cappedUpdate {m : Memory} {old new : ℕ} (h : bounded old m)
    (grow : old≤new) (dst : ℕ) (v : ℤ) (ok : v.natAbs≤new) :
    bounded new (Function.update m dst v) := by
  intro j
  by_cases eq : j=dst
  · subst j; simpa using ok
  · exact (Function.update_of_ne eq ..) ▸ (h j).trans grow

private theorem width_of_input (p g : ℤ) :
    bounded (serialize [p,g]).length (inputMemory [p,g]) := by
  let n := (serialize [p,g]).length
  have len : n=5+(binaryDigits p.natAbs).length+(binaryDigits g.natAbs).length := by
    simp [n,serialize,serializeInteger]; omega
  have each (z : ℤ) (v : ℤ) (h : v ∈ serializeInteger z) :
      v.natAbs ≤ max 1 (binaryDigits z.natAbs).length := by
    simp only [serializeInteger,List.mem_cons] at h
    rcases h with rfl|rfl|digit
    · split <;> simp
    · simp
    · obtain ⟨a,am,rfl⟩ := List.mem_map.mp digit
      by_cases zz : z.natAbs=0
      · simp [binaryDigits,zz] at am; simp [am]
      · have a2 := Nat.digits_lt_base (by decide : 1<2)
          (show a ∈ Nat.digits 2 z.natAbs by simpa [binaryDigits,zz] using am)
        change a≤max 1 (binaryDigits z.natAbs).length
        omega
  intro j
  by_cases inRange : j<n
  · have gj := List.getElem_mem (l:=serialize [p,g]) inRange
    change ((serialize [p,g]).getD j 0).natAbs≤n
    rw [← List.getElem_eq_getD (h:=inRange)]
    generalize (serialize [p,g])[j]=v at gj ⊢
    change v ∈ (2 : ℤ)::(serializeInteger p ++ (serializeInteger g ++ [])) at gj
    simp only [List.append_nil,List.mem_cons,List.mem_append] at gj
    rcases gj with rfl|p'|g'
    · change 2≤n;omega
    · have := each p v p';omega
    · have := each g v g';omega
  · simp [inputMemory,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt inRange)]

private theorem step_cap {n t : ℕ} {x y : State} (hx : bounded (cap n t x.pc) x.memory)
    (r : step initialCode x=some y) : bounded (cap n (t+1) y.pc) y.memory := by
  obtain ⟨pc,m⟩ := x
  change bounded (cap n t pc) m at hx
  have small : pc<9 := by
    by_contra! outside
    have size : initialCode.length=9 := by decide
    have miss : initialCode.getD pc .halt=.halt := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : initialCode.length≤pc)]
    simp only [step,miss] at r
    cases r
  interval_cases pc
  · have f : initialCode.getD 0 .halt=.arithmetic .add (reg 2) (imm 4) (.direct 0) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    exact (Int.natAbs_add_le ..).trans (by simp [cap] at hx ⊢; have := hx 2;omega)
  · have f : initialCode.getD 1 .halt=.arithmetic .add (reg 2) (ind 0) (.direct 1) := rfl
    by_cases pos : 0≤m 0
    · simp only [step,f] at r
      simp [IntRAM.read,arithmetic,address,pos] at r
      subst y
      apply cappedUpdate hx (by simp [cap] <;> omega)
      exact (Int.natAbs_add_le ..).trans (by simp [cap] at hx ⊢; have := hx 2;have := hx (m 0).toNat;omega)
    · simp only [step,f] at r
      simp [IntRAM.read,pos] at r
  · have f : initialCode.getD 2 .halt=.arithmetic .add (reg 1) (imm 4) (.direct 1) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    exact (Int.natAbs_add_le ..).trans (by simp [cap] at hx ⊢;have := hx 1;omega)
  · have f : initialCode.getD 3 .halt=.arithmetic .add (reg 1) (imm 256) (.direct 0) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    exact (Int.natAbs_add_le ..).trans (by simp [cap] at hx ⊢;have := hx 1;omega)
  · have f : initialCode.getD 4 .halt=.branch .lt (reg 1) (imm 2) 9 := rfl
    simp only [step,f] at r
    simp [IntRAM.read,comparison] at r
    subst y
    intro j;have := hx j;split <;> simp [cap] at * <;> omega
  · have f : initialCode.getD 5 .halt=.arithmetic .add (ind 1) (imm 0) (.indirect 0) := rfl
    by_cases p1 : 0≤m 1 <;> by_cases p0 : 0≤m 0 <;> simp only [step,f] at r <;> simp [IntRAM.read,arithmetic,address,p0,p1] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    have := hx (m 1).toNat;simp [cap] at *;omega
  · have f : initialCode.getD 6 .halt=.arithmetic .add (reg 0) (imm (-1)) (.direct 0) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    have hh := Int.natAbs_add_le (m 0) (-1)
    have := hx 0;simp [cap] at *;omega
  · have f : initialCode.getD 7 .halt=.arithmetic .add (reg 1) (imm (-1)) (.direct 1) := rfl
    simp only [step,f] at r
    simp [IntRAM.read,arithmetic,address] at r
    subst y
    apply cappedUpdate hx (by simp [cap] <;> omega)
    have hh := Int.natAbs_add_le (m 1) (-1)
    have := hx 1;simp [cap] at *;omega
  · have f : initialCode.getD 8 .halt=.branch .eq (imm 0) (imm 0) 4 := rfl
    simp only [step,f] at r
    simp [IntRAM.read,comparison] at r
    subst y
    intro j;have := hx j;simp [cap] at *;omega


def ticks (input:List ℤ):ℕ:=4+(5*((serialize input).length-2)+1)

theorem initial_run (p g:ℤ):∃m,
    run initialCode ⟨0,inputMemory [p,g]⟩ (ticks [p,g])=some ⟨9,m⟩ ∧
    m 0=257 ∧ m 1=1 ∧ m 258=((binaryDigits p.natAbs).length:ℤ) ∧
    ∀j,2≤j→j<(serialize [p,g]).length→m (j+256)=inputMemory [p,g] j:=by
  exact ANT.Ch4.TwoSquaresMachine.InputRelocation.setup_relocates initialCode 0 false p g (by
    intro j hj
    change j<9 at hj
    interval_cases j <;>rfl)

theorem prefix_bound (p g:ℤ) (t:ℕ) (u:State)
    (h:run initialCode ⟨0,inputMemory [p,g]⟩ t=some u):
    ∀j,(u.memory j).natAbs≤512*((serialize [p,g]).length+t+1):=by
  have all (t:ℕ):∀u,run initialCode ⟨0,inputMemory [p,g]⟩ t=some u→
      bounded (cap (serialize [p,g]).length t u.pc) u.memory:=by
    induction t with
    | zero => intro u h;cases h;simpa [cap]using width_of_input p g
    | succ t ih =>
      intro u h
      simp only [run] at h
      cases prev:run initialCode ⟨0,inputMemory [p,g]⟩ t with
      | none => simp [prev]at h
      | some z => rw [prev]at h;exact step_cap (ih z prev) h
  intro j
  have b:=all t u h j
  unfold cap at b
  split at b <;>omega

private theorem before {P:Program} {s z:State} {t k:ℕ}
    (h:run P s (t+k)=some z):∃u,run P s t=some u:=by
  induction k generalizing z with
  | zero => exact ⟨z,h⟩
  | succ k ih =>
    rw [Nat.add_succ,run]at h
    cases prev:run P s (t+k) with
    | none => simp [prev]at h
    | some u => exact ih prev

theorem prefix_lift (P:Program) (loc:AKS.IntProgram.Placed P 0 initialCode)
    (s u:State) (n:ℕ) (h:run initialCode s n=some u):run P s n=some u:=by
  have one {s u:State} (h:step initialCode s=some u):step P s=some u:=by
    have small:s.pc<9:=by
      by_contra! far
      have fetch:initialCode.getD s.pc .halt=.halt:=by
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show initialCode.length≤s.pc by change 9≤s.pc;omega)]
      simp only [step,fetch]at h
      cases h
    have fetch:P.getD s.pc .halt=initialCode.getD s.pc .halt:=by simpa using loc s.pc small
    simpa only [step,fetch]using h
  induction n generalizing u with
  | zero => exact h
  | succ n ih =>
    simp only [run]at h ⊢
    cases prev:run initialCode s n with
    | none => simp [prev]at h
    | some v => rw [prev]at h;rw [ih v prev];exact one h

theorem prefix_path (P:Program) (loc:AKS.IntProgram.Placed P 0 initialCode) (p g:ℤ):
    ∃m,BoundedPath P ⟨0,inputMemory [p,g]⟩ ⟨9,m⟩ (ticks [p,g])
      (512*((serialize [p,g]).length+ticks [p,g]+1)) ∧
    m 0=257 ∧ m 1=1 ∧ m 258=((binaryDigits p.natAbs).length:ℤ) ∧
    (∀j,2≤j→j<(serialize [p,g]).length→m (j+256)=inputMemory [p,g] j) ∧
    (∀t≤ticks [p,g],∀u,run P ⟨0,inputMemory [p,g]⟩ t=some u→
      ∀j,(u.memory j).natAbs≤512*((serialize [p,g]).length+t+1)):=by
  obtain ⟨m,run,zero,one,width,heap⟩:=initial_run p g
  have safe:∀t≤ticks [p,g],∀u,ANTLocal.IntRAM.run P ⟨0,inputMemory [p,g]⟩ t=some u→
      ∀j,(u.memory j).natAbs≤512*((serialize [p,g]).length+t+1):=by
    intro t ht u actual
    obtain ⟨v,past⟩:=before (P:=initialCode) (s:=⟨0,inputMemory [p,g]⟩) (z:=⟨9,m⟩) (t:=t) (k:=ticks [p,g]-t) (by simpa only [Nat.add_sub_of_le ht]using run)
    have equal: v=u:=Option.some.inj ((prefix_lift P loc _ v t past).symm.trans actual)
    subst u
    exact prefix_bound p g t v past
  refine ⟨m,⟨ticks [p,g],le_rfl,prefix_lift P loc _ _ _ run,?_⟩,zero,one,width,heap,safe⟩
  intro t ht u actual j
  exact (safe t ht u actual j).trans (by omega)
end ANTLocal.Ch15.SEFInputRelocation
end
