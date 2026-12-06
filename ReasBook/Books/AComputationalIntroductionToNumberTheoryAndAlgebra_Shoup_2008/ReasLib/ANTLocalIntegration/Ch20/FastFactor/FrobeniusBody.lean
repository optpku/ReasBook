/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusBudget
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusOutput
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.B2Machine

def frobeniusBodyCode (e : ℕ) : Program :=
  frobeniusLoadCode e ++ batchOutputCode (e+42)

/-- Recover the exact Fin-indexed formulation, including the exponent lookup used by the exercise. -/
theorem frobenius_rows_spec {F : Type*} [Field F] [Fintype F] (f : F[X]) (m : ℕ) (hm : f.Monic) :
    let q := Fintype.card F
    let ps := composeTables f ((X^q)%ₘf) m
    let exps := (List.range (m-1)).map (fun i => i+1) ++ (List.range (m-1)).map (fun i => (i+1)*m)
    ps.length=exps.length ∧ ∀ i : Fin ps.length, (ps.get i).degree < f.degree ∧
      AdjoinRoot.mk f (ps.get i)=AdjoinRoot.root f ^ (q^(exps[i.val]?.getD 0)) := by
  let q := Fintype.card F
  let xq := ((X : F[X])^q)%ₘf
  have im : AdjoinRoot.mk f xq=AdjoinRoot.root f^q := by
    rw [show AdjoinRoot.mk f xq=AdjoinRoot.mk f ((X : F[X])^q) from
      AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _),map_pow,AdjoinRoot.mk_X]
  obtain ⟨len,low,allEq⟩ := composeTables_spec f xq hm m im
  refine ⟨len,fun i => ⟨low _ (List.get_mem _ _),?_⟩⟩
  have atIndex := congrArg (fun (l : List (AdjoinRoot f)) => l[i.val]?) allEq
  have in1 : i.val < (composeTables f xq m).length := i.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem in1,Option.map_some] at atIndex
  have exIn : i.val<((List.range (m-1)).map (fun j => j+1) ++
    (List.range (m-1)).map (fun j => (j+1)*m)).length := i.isLt.trans_eq len
  simpa only [xq,q,List.get_eq_getElem,List.getElem?_eq_getElem exIn,Option.map_some,Option.some.injEq,Option.getD_some]
    using atIndex

set_option maxRecDepth 8192 in
/-- The body between the input-power startup and final natural-header flush. The constants
are explicit for every A and no bound is assumed on the input-field cardinality. -/
theorem frobenius_body_run {F : Type*} [Field F] [Fintype F] (P : Program) (I : FieldRAM.Input F)
    (t e k A : ℕ) (f : F[X]) (hm : f.Monic) (hd : 0<f.natDegree)
    (mBound : k+2 ≤ A*(f.natDegree.sqrt+1)) (s : State F)
    (loc : Placed P e (frobeniusBodyCode e))
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (pc : s.pc=e) (live : s.status=.running) (count : s.naturals 700=k+2)
    (block : s.naturals 85=f.natDegree.sqrt+1)
    (reg : PowerRegs s f.natDegree (Fintype.card F) 0)
    (banks : PowerBanks s f.natDegree f (X%ₘf) ((X^(Fintype.card F))%ₘf))
    (empty : ∀ j, 9*f.natDegree+3 ≤ j → s.fields j=0) :
    let q := Fintype.card F
    let ps := composeTables f ((X^q)%ₘf) (k+2)
    let coeff := (ps.map polynomialCoefficients).flatten
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             z.pc=e+533 ∧ z.status=.running ∧ z.naturals 22=ps.length ∧
             z.naturals 23=ps.length+64 ∧ z.naturals 1=coeff.length ∧
             (∀ i (hi : i<ps.length), z.naturals (ps.length+64+2+i)=ps[i].natDegree+1) ∧
             (∀ j (hj : j<coeff.length),z.fields j=coeff[j]) ∧
             z.fieldOps ≤ s.fieldOps+(100*A)*f.natDegree^3 ∧
             z.fieldSpace ≤ max s.fieldSpace ((18+8*A)*f.natDegree*(f.natDegree.sqrt+1)) := by
  let d := f.natDegree
  let q := Fintype.card F
  let h := d.sqrt+1
  let src := 9*d+3
  let p := src+h*d
  let temp := p+(k+2+1)*(h*h)
  let xq := ((X : F[X])^q)%ₘf
  obtain ⟨load,output⟩ := placed_append loc
  have len : (frobeniusLoadCode e).length=42 := rfl
  have oloc : Placed P (e+42) (batchOutputCode (e+42)) := by simpa only [len] using output
  have ne : f≠1 := fun bad => by simp [bad] at hd
  have baseLow := natDegree_modByMonic_lt (X : F[X]) hm ne
  have qs := natDegree_modByMonic_lt ((X : F[X])^q) hm ne
  have fits : d≤h*h := (Nat.lt_succ_sqrt d).le
  have im : AdjoinRoot.mk f xq=AdjoinRoot.root f^q := by
    rw [show AdjoinRoot.mk f xq=AdjoinRoot.mk f ((X : F[X])^q) from
      AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _),map_pow,AdjoinRoot.mk_X]
  obtain ⟨a, u, path, ready, args, coeff, zeros, noFee, room⟩ :=
    frobenius_load_run P e (k+2) h q f (X%ₘf) xq s load pc live count block reg banks baseLow fits empty
  have stage := RadicalProduct.advance_path I path (t:=t) entry
  obtain ⟨b, finish, go, num, dir, fieldN, widths, cells, fee, cap⟩ :=
    batch_output_run P I (t+a) (e+42) src p temp h k f xq hm hd fits qs im oloc u stage
      ready args coeff zeros le_rfl rfl rfl
  obtain ⟨money,space⟩ := frobenius_batch_budget A d k hd mBound
  refine ⟨a+b,?_⟩; dsimp only
  rw [← Nat.add_assoc]
  refine ⟨finish.trans (by omega),go,num,dir,fieldN,widths,cells,?_,?_⟩
  · rw [noFee] at fee
    exact fee.trans (by simpa only [Nat.add_assoc] using Nat.add_le_add_left money s.fieldOps)
  · apply cap.trans
    apply max_le
    · apply room.trans; apply max_le_max_left
      change p+d ≤ (18+8*A)*d*h
      change p+(2*(k+1)+1)*(h*h)+1 ≤ (18+8*A)*d*h at space
      have cover : h*h ≤ (2*(k+1)+1)*(h*h) := Nat.le_mul_of_pos_left _ (by omega)
      exact (show p+d ≤ p+(2*(k+1)+1)*(h*h)+1 by omega).trans space
    · exact (le_max_of_le_right space)

end ANTLocal.Ch20.FastFactor
end
