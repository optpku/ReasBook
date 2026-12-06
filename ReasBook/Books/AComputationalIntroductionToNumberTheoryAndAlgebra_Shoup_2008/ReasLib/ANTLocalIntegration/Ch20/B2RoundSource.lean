/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundInputCoordinates
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisInput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.OutputCode
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.RoundSource
open Polynomial ANTLocal.Computation Machine B2Machine

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

theorem rawFields (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) :
    (b2RoundInput f g c H).fields = List.ofFn c ++
      ((b2Input f g).fields ++ (H.toList.map polynomialCoefficients).flatten) := by
  simp [b2RoundInput,b2Input,polynomialInput,List.map_append,List.flatten_append,List.append_assoc]

theorem fieldSize (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X])
    (agenda : BlockAgenda f H.toList) :
    (b2RoundInput f g c H).fields.length=r+rowOffset g (f.natDegree+1) r+f.natDegree+H.card := by
  rw [rawFields,List.length_append,List.length_append,List.length_ofFn,b2Input_span,
    packed_length,agenda.totalDegree,Finset.length_toList]
  omega

theorem raw_basis (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X])
    (i : Fin r) (j : ℕ) (hj : j<rowWidth g i) :
    (FieldRAM.initial (b2RoundInput f g c H)).fields (r+rowOffset g (f.natDegree+1) i+j)=
      (g i).coeff j := by
  let W := f.natDegree+1
  have fit : rowOffset g W i+j < (b2Input f g).fields.length := by
    rw [b2Input_span]
    change rowOffset g W i+j < rowOffset g W r
    have next := rowOffset_mono g W (show i.val+1 ≤ r from i.isLt)
    rw [rowOffset_succ] at next
    omega
  change ((b2RoundInput f g c H).fields[_]?).getD 0=_
  rw [rawFields,Nat.add_assoc,List.getElem?_append_right (by simp),List.length_ofFn,
    Nat.add_sub_cancel_left,List.getElem?_append_left fit]
  exact initial_basis_coeff f g i j hj

theorem raw_factor_width (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X])
    (i : ℕ) (hi : i<H.toList.length) :
    (FieldRAM.initial (b2RoundInput f g c H)).naturals (4+r+i)=H.toList[i].natDegree+1 := by
  change ((b2RoundInput f g c H).naturals[_]?).getD 0=_
  rw [b2RoundInput_naturals]
  rw [show 4+r+i=(r+i)+4 by omega]
  simp only [List.map_cons,List.map_append,List.cons_append,List.nil_append,List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp),List.length_map,List.length_ofFn,Nat.add_sub_cancel_left,
    List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

theorem factor_index (ps : List F[X]) (i j : ℕ) (hi : i<ps.length)
    (hj : j<ps[i].natDegree+1) :
    let k := (fieldPrefix ps i).length+j
    k < (ps.map polynomialCoefficients).flatten.length ∧
      (ps.map polynomialCoefficients).flatten[k]?=some (ps[i].coeff j) := by
  let right := ((ps.drop (i+1)).map polynomialCoefficients).flatten
  have slice : (ps.map polynomialCoefficients).flatten =
      fieldPrefix ps i ++ (polynomialCoefficients ps[i] ++ right) := by
    rw [←List.append_assoc,←fieldPrefix_succ ps hi]
    simp only [right,fieldPrefix,←List.flatten_append,←List.map_append,List.take_append_drop]
  have len : (polynomialCoefficients ps[i]).length=ps[i].natDegree+1 := by simp [polynomialCoefficients]
  dsimp only
  rw [slice]
  constructor
  · simp only [List.length_append,len]; omega
  · rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (len ▸ hj)]
    simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos hj]

theorem raw_factor (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X])
    (i j : ℕ) (hi : i<H.toList.length) (hj : j<H.toList[i].natDegree+1) :
    let k := r+rowOffset g (f.natDegree+1) r+(fieldPrefix H.toList i).length+j
    k < (b2RoundInput f g c H).fields.length ∧
      (FieldRAM.initial (b2RoundInput f g c H)).fields k=H.toList[i].coeff j := by
  obtain ⟨lt,cell⟩ := factor_index H.toList i j hi hj
  dsimp only
  constructor
  · rw [rawFields,List.length_append,List.length_append,List.length_ofFn,b2Input_span]
    omega
  · change ((b2RoundInput f g c H).fields[_]?).getD 0=_
    rw [rawFields, Nat.add_assoc, Nat.add_assoc, List.getElem?_append_right (by simp),
      List.length_ofFn,Nat.add_sub_cancel_left,List.getElem?_append_right (by rw [b2Input_span];omega),
      b2Input_span]
    rw [Nat.add_sub_cancel_left,cell]
    rfl

end ANTLocal.Ch20.Berlekamp.RoundSource
end
