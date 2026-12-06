/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_1
import Mathlib.Tactic

/-! Finish the compact Frobenius-table output. The degree-width metadata is
staged above the writable prefix, even when its length exceeds register 23. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch20.DdfMachine

def tableHeader : Program := [.natConst 7 2,.natAdd 8 23 7,.natConst 7 0,.natAdd 0 22 7]
def tableOutputCode (e : ℕ) : Program := tableHeader ++ serializationTape (e+4)

private theorem next_tick {F : Type*} [Ring F] (P : Program) (I : Input F) (t : ℕ) :
    run P I (t+1)=step P (run P I t) := rfl
attribute [local irreducible] run

/-- Publish all natural widths, then halt. The field coefficients already
occupy the exact canonical prefix and survive these instructions. -/
theorem table_output_run {F : Type*} [Field F] (P : Program) (I : Input F) (t e : ℕ)
    (ns : List ℕ) (fs : List F) (s : State F) (same : run P I t=s)
    (site : ∀ i<36, P[e+i]?=(tableOutputCode e)[i]?) (pc : s.pc=e) (go : s.status=.running)
    (n : s.naturals 22=ns.length) (b : s.naturals 23=ns.length+64) (l : s.naturals 1=fs.length)
    (natData : ∀ (i : ℕ) (hi : i<ns.length), s.naturals (ns.length+64+2+i)=ns[i])
    (fieldData : ∀ (i : ℕ) (hi : i<fs.length), s.fields i=fs[i]) :
    let z := run P I (t+4+serializationFuel ns.length)
    z.status=.done ∧ readOutput z=⟨ns,fs⟩ ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=max s.fieldSpace fs.length := by
  have h0 : P[e]?=some (.natConst 7 2) := by
    have := site 0 (by decide)
    rw [Nat.add_zero] at this
    exact this
  have h1 : P[e+1]?=some (.natAdd 8 23 7) := site 1 (by decide)
  have h2 : P[e+2]?=some (.natConst 7 0) := site 2 (by decide)
  have h3 : P[e+3]?=some (.natAdd 0 22 7) := site 3 (by decide)
  let mem := Function.update (Function.update (Function.update (Function.update s.naturals 7 2)
    8 (ns.length+64+2)) 7 0) 0 ns.length
  let u : State F := {s with pc:=e+4,naturals:=mem}
  have prep : run P I (t+4)=u := by
    rw [show t+4=t+1+1+1+1 from rfl,next_tick,next_tick,next_tick,next_tick,same]
    simp [step,pc,go,h0,h1,h2,h3,nextNat,u,mem,n,b,Nat.add_assoc]
  have endSite (i : ℕ) (hi : i<32) : P[e+4+i]?=(serializationTape (e+4))[i]? := by
    simpa only [Nat.add_assoc,tableOutputCode,
      List.getElem?_append_right (by change 4≤4+i; omega : tableHeader.length≤4+i),
      show tableHeader.length=4 from rfl,Nat.add_sub_cancel_left] using site (4+i) (by omega)
  obtain ⟨done,hn,hf,nsame,fsame,fee,room⟩ := serialization_correct
    (code:=P) (input:=I) (time:=t+4) (entry:=e+4) (count:=ns.length) (fieldLen:=fs.length)
    (metaBase:=ns.length+64+2) endSite (prep ▸ rfl) (by rw [prep]; exact go)
    (by rw [prep];simp [u,mem]) (by rw [prep];simpa [u,mem] using l)
    (by rw [prep];simp [u,mem]) (by omega) (by omega)
  rw [prep] at nsame fsame fee room
  refine ⟨done,?_,fee,room⟩
  have output_ext {a b : Output F} (hnat : a.naturals=b.naturals) (hfield : a.fields=b.fields) : a=b := by
    cases a; cases b; congr
  apply output_ext
  · apply List.ext_getElem
    · simp [readOutput,hn]
    · intro i hA hB
      change (List.ofFn _)[i]=ns[i]
      rw [List.getElem_ofFn]
      rw [nsame i hB]
      simpa [u,mem,Function.update_of_ne (by omega : ns.length+64+2+i≠0),
        Function.update_of_ne (by omega : ns.length+64+2+i≠7),
        Function.update_of_ne (by omega : ns.length+64+2+i≠8)] using natData i hB
  · apply List.ext_getElem
    · simp [readOutput,hf]
    · intro i hA hB
      change (List.ofFn _)[i]=fs[i]
      rw [List.getElem_ofFn]
      exact (congrFun fsame i).trans (fieldData i hB)

end ANTLocal.Ch20.FastFactor
