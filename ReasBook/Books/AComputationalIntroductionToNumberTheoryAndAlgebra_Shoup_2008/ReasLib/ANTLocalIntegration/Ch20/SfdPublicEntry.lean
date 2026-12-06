/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FieldCardinalityParameters
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_3_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2LocalReduce
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.NaturalCode
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.PublicSFD
open Polynomial ANTLocal.Computation FieldRAM
open ANTLocal.Ch20.EDFMachine (NatCommand controlState)
open ANTLocal.Ch20.Berlekamp.LocalReduction (shift)

def setup : List NatCommand := [.add 2 1 3,.add 1000 0 3]
def clean : List NatCommand :=
  [.add 0 1001 1003,.add 1 1002 1003,.constant 1000 0,.constant 1001 0,.constant 1002 0,
   .constant 1003 0,.constant 1004 0,.constant 1005 0,.constant 1006 0]
def publicHeader : Program := setup.map NatCommand.emit ++ (CardinalityParameters.code 2 15 ++ clean.map NatCommand.emit)
def tape (body : Program) : Program := publicHeader ++ body.map (shift publicHeader.length)
def shifted {F : Type*} (s : State F) : State F := {s with pc:=publicHeader.length+s.pc}

private theorem prefix_controls {F : Type*} [Ring F] (P : Program) (e : ℕ) (cs : List NatCommand)
    (s : State F) (loc : ∀ i<cs.length,P[e+i]?=(cs.map NatCommand.emit)[i]?)
    (pc : s.pc=e) (go : s.status=.running) :
    (step P)^[cs.length] s=controlState cs s := by
  induction cs generalizing e s with
  | nil => rfl
  | cons op cs ih =>
    have hits : P[s.pc]?=some op.emit := by simpa [pc] using loc 0 (by simp)
    have one : step P s=op.apply s := by
      rw [step,if_neg (by simpa using go),hits]
      cases op <;> rfl
    rw [List.length_cons,Function.iterate_succ_apply,one]
    apply ih (e+1) (op.apply s)
    · intro i hi
      have sub := loc (i+1) (by simp;omega)
      rw [List.map_cons,List.getElem?_cons_succ] at sub
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using sub
    · simp [NatCommand.apply,pc]
    · exact go

private theorem controls_setup (P : Program) (body : Program) (all : P=tape body) :
    (∀ i<setup.length,P[0+i]?=(setup.map NatCommand.emit)[i]?) ∧
    (∀ i<13,P[2+i]?=(CardinalityParameters.code 2 15)[i]?) ∧
    (∀ i<clean.length,P[15+i]?=(clean.map NatCommand.emit)[i]?) := by
  subst P
  refine ⟨?_,?_,?_⟩
  · intro i hi;change i<2 at hi;interval_cases i <;> rfl
  · intro i hi;interval_cases i <;> rfl
  · intro i hi;change i<9 at hi;interval_cases i <;> rfl

private theorem rollback {F : Type*} [Field F] (f : F[X]) (q p w : ℕ) (b : State F)
    (h : CardinalityParameters.Frame (controlState setup (initial (polynomialInput [q] [f]))) b 15 q p 1 w) :
    controlState clean b=shifted (initial (polynomialInput [p,w] [f])) := by
  let start := initial (polynomialInput [q] [f])
  let target := initial (polynomialInput [p,w] [f])
  let z := controlState clean b
  have hi (i : ℕ) (low : 3 ≤ i) (away : i<1000 ∨ 1006 < i) : b.naturals i=0 := by
    rw [h.retained i (by omega)]
    change (controlState setup start).naturals i=0
    have initz : start.naturals i=0 := by
      change [q,f.natDegree+1][i]?.getD 0=0
      rw [List.getElem?_eq_none (by change 2 ≤ i;omega)];rfl
    simp (disch := omega) [setup,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,initz]
  have n2 : b.naturals 2=f.natDegree+1 := by
    rw [h.retained 2 (by decide)]
    simp [setup,controlState,NatCommand.apply,NatCommand.effect,initial,polynomialInput]
  have ext (i : ℕ) : z.naturals i=target.naturals i := by
    by_cases lo : i<3
    · interval_cases i <;> simp [z,clean,controlState,NatCommand.apply,NatCommand.effect,target,initial,
        polynomialInput,h.prime,h.exponent,h.zero,n2]
    · have targ : target.naturals i=0 := by
        change [p,w,f.natDegree+1][i]?.getD 0=0
        rw [List.getElem?_eq_none (by simpa using (show 3 ≤ i by omega))];rfl
      rw [targ]
      by_cases atScratch : 1000 ≤ i ∧ i ≤ 1006
      · obtain ⟨_,_⟩ := atScratch
        interval_cases i <;> rfl
      · simp (disch := omega) [z,clean,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,hi i (by omega) (by omega)]
  have pc : z.pc=24 := by change b.pc+9=24;rw [h.point]
  have equal {a b : State F} (h0 : a.pc=b.pc) (h1 : a.naturals=b.naturals) (h2 : a.fields=b.fields)
      (h3 : a.status=b.status) (h4 : a.fieldOps=b.fieldOps) (h5 : a.fieldSpace=b.fieldSpace) : a=b := by
    cases a;cases b;congr
  exact equal pc (funext ext) h.fields h.live h.ops h.space

private theorem shift_step {F : Type*} [Field F] (body : Program) (s : State F) :
    step (tape body) (shifted s)=shifted (step body s) := by
  classical
  have read : (tape body)[publicHeader.length+s.pc]?=body[s.pc]?.map (shift publicHeader.length) := by
    simp [tape,List.getElem?_append_right (Nat.le_add_right _ _)]
  by_cases go : s.status=.running
  · simp only [step,shifted,go,ne_eq,not_true_eq_false,if_false,read]
    cases found : body[s.pc]? with
    | none => rfl
    | some op => cases op <;> simp [shift,nextNat,nextField,touch,Nat.add_assoc,go] <;> (split <;> simp_all)
  · simp [step,shifted,go]

private theorem run_iterate {F : Type*} [Ring F] (code : Program) (I : Input F) (n : ℕ) :
    run code I n=(step code)^[n] (initial I) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,Function.iterate_succ_apply']

theorem enters {F : Type*} [Field F] (body : Program) (f : F[X]) (q p w : ℕ)
    (prime : p.Prime) (wpos : 0<w) (card : q=p^w) :
    ∃ n, ∀ fuel, run (tape body) (polynomialInput [q] [f]) (n+fuel)=
      shifted (run body (polynomialInput [p,w] [f]) fuel) := by
  let P := tape body
  let s := initial (polynomialInput [q] [f])
  let a := controlState setup s
  obtain ⟨aSite,cSite,bSite⟩ := controls_setup P body rfl
  have setupRun : (step P)^[2] s=a := prefix_controls P 0 setup s aSite rfl rfl
  have value : a.naturals 1000=q := by simp [a,setup,controlState,NatCommand.apply,NatCommand.effect,s,initial,polynomialInput]
  obtain ⟨k,b,work,h⟩ := CardinalityParameters.prime_power_parameters P 2 15 q p w a cSite rfl rfl value prime wpos card
  have endRun : (step P)^[9] b=controlState clean b := prefix_controls P 15 clean b bSite h.point h.live
  refine ⟨9+k+2,?_⟩
  intro fuel
  induction fuel with
  | zero =>
    rw [Nat.add_zero,run_iterate,Function.iterate_add_apply,Function.iterate_add_apply]
    change (step P)^[9] ((step P)^[k] ((step P)^[2] s))=_
    rw [setupRun,work,endRun]
    exact rollback f q p w b h
  | succ n ih =>
    rw [Nat.add_succ,run,ih,run,shift_step]


private theorem characteristic_budget (d p w q : ℕ) (prime : p.Prime) (nonempty : 0<d)
    (card : q=p^w) : d^2+(d*(w-1)*Nat.size p+p-1)/p ≤ 4*(d^2+d*Nat.size q) := by
  have base : 2 ≤ Nat.size p := Nat.size_le_size prime.two_le
  have one : 0 < Nat.size p := by omega
  have logp : 2^(Nat.size p-1) ≤ p := Nat.lt_size.mp (by omega)
  have lift : 2^((Nat.size p-1)*w) ≤ q := by rw [card,pow_mul];gcongr
  have logq := Nat.lt_size.mpr lift
  have twice : Nat.size p ≤ 2*(Nat.size p-1) := by omega
  have h1 := Nat.mul_le_mul_left (w-1) twice
  have h2 := Nat.mul_le_mul_right (2*(Nat.size p-1)) (Nat.sub_le w 1)
  have bound : (w-1)*Nat.size p ≤ 2*Nat.size q := by
    nlinarith only [h1,h2,logq]
  let x := d*(w-1)*Nat.size p
  have div : (x+p-1)/p ≤ x+1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul prime.pos).mpr
    nlinarith only [prime.two_le,Nat.mul_le_mul_left x (show 1 ≤ p from prime.pos),Nat.sub_le (x+p) 1]
  have dbound := Nat.mul_le_mul_left d bound
  have dpos : 1 ≤ d^2 := Nat.one_le_pow _ _ nonempty
  dsimp only [x] at div
  nlinarith only [div,dbound,dpos]

/-- Square-free decomposition now accepts the book's public cardinality-only input.
The characteristic, extension degree and per-block multiplicities are computed by
the program. Natural counter setup leaves domain charges and workspace unchanged. -/
theorem public_sfd :
    ∃ (code : Program) (C : ℕ), 0<C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → 0<f.natDegree →
      ∃ (out : Output F) (blocks : List (F[X]×ℕ)),
        factorizationOutput out blocks ∧ squarefreeDecomposition f blocks ∧
        ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) out
          (C*(f.natDegree^2+f.natDegree*Nat.size (Fintype.card F))) (C*(f.natDegree+1)^2) := by
  obtain ⟨body,C,cpos,computes⟩ := Theorem_20_3_3.squarefree_decomposition_complexity
  refine ⟨tape body,4*C,by omega,?_⟩
  intro F _ _ f hm hd
  obtain ⟨p,_,w,prime,card⟩ := FiniteField.card' F
  obtain ⟨out,bs,encode,sfd,time,used,room,run,limit,space⟩ := computes F p w f prime w.2 card hm hd
  obtain ⟨time0,compareRun⟩ := enters body f _ p w prime w.2 card
  refine ⟨out,bs,encode,sfd,time0+time,used,room,?_,?_,?_⟩
  · unfold Executes at run ⊢
    rw [compareRun]
    exact run
  · have bound := Nat.mul_le_mul_left C (characteristic_budget f.natDegree p w _ prime hd card)
    exact limit.trans (bound.trans_eq (by ring))
  · change room ≤ _+_ at space ⊢
    exact space.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : C ≤ 4*C)) _)

end ANTLocal.Ch20.PublicSFD
end
