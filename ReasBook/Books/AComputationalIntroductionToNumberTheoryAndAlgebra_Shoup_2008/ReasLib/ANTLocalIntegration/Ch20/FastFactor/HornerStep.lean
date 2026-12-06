/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BlockMachine
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BabyMultiply
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.FrobeniusMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B1Machine ANTLocal.Ch20.Berlekamp.B2Machine

def hornerStepCode (e : ℕ) : Program :=
  deterministic (rowMultiplyCode e) ++ dotCode (e + 68)

/-- One modular Horner step on the actual field RAM. First the accumulator is
multiplied modulo f. The rectangular dot sweep then adds the next digit in place. -/
theorem horner_step_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src coef temp d h row : ℕ) (f g giant x : F[X]) (powers : ℕ → F[X])
    (mf : f.Monic) (df : f.natDegree = d) (hd : 0 < d)
    (gx : giant.natDegree < d) (xx : x.natDegree < d)
    (loc : Placed P e (hornerStepCode e))
    (s : State F) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : DotAt s e src coef (3*d+1) temp d h) (ctrl : RowControls s d)
    (acc : ∀ k < d, s.fields (3*d+1+k) = x.coeff k)
    (base : ∀ k < d, s.fields (d+1+k) = giant.coeff k)
    (modulus : ∀ k < d, s.fields k = f.coeff k)
    (zero : ∀ k < 2*d, s.fields (6*d+1+k) = 0)
    (rows : ∀ i < h, ∀ j < d, s.fields (src+i*d+j) = (powers i).coeff j)
    (weights : ∀ i < h, s.fields (coef+i) = g.coeff (row*h+i))
    (hs : 9*d+3 ≤ src) (hc : 9*d+3 ≤ coef) (ht : 9*d+3 ≤ temp)
    (tm : temp < src ∨ src+h*d ≤ temp) (tc : temp < coef ∨ coef+h ≤ temp) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             DotAt z (e+83) (src+h*d) (coef+h) (3*d+1) temp d 0 ∧
             (∀ j < d, z.fields (3*d+1+j) =
               (((x*giant)%ₘf) + blockPolynomial g powers h row).coeff j) ∧
             (∀ j, 9*d+3 ≤ j → j ≠ temp → z.fields j = s.fields j) ∧
             (∀ k < d, z.fields (d+1+k) = giant.coeff k) ∧
             (∀ k < d, z.fields k = f.coeff k) ∧
             (∀ k < 2*d, z.fields (6*d+1+k) = 0) ∧
             (∀ i, 14 ≤ i → ¬dotTouched i → z.naturals i = s.naturals i) ∧
             z.fieldOps = s.fieldOps + 4*d*d + 2*d*h ∧
             z.fieldSpace ≤ max s.fieldSpace (max (src+h*d) (max (coef+h) (temp+1))) := by
  let raw := RandomFieldRAM.deterministicCode P
  change FieldRAM.run raw I t = s at entry
  let u := FieldRAM.run raw I (t + rowMultiplyFuel d)
  obtain ⟨mulLoc, dotLoc⟩ := placed_append loc
  have fetch (j) (hj : j < 68) : raw[e+j]? = (rowMultiplyCode e)[j]? := by
    have bound : j < (rowMultiplyCode e).length := by rwa [rowMultiplyCode_length]
    rw [List.getElem?_eq_getElem bound]
    exact det_fetch (placed_det mulLoc (List.getElem?_eq_getElem bound))
  obtain ⟨pc, go, charge, room, naturals, data, cleared, frame⟩ :=
    rowMultiply_correct raw I t e d f giant x fetch (entry ▸ st.pc) (entry ▸ st.go)
      (entry ▸ ctrl) mf df hd gx xx (entry ▸ acc) (entry ▸ base) (entry ▸ modulus) (entry ▸ zero)
  have naturals' (i) (hi : 14 ≤ i) : u.naturals i = s.naturals i := by
    simpa only [entry] using naturals i hi
  have st' : DotAt u (e+68) src coef (3*d+1) temp d h := by
    refine ⟨pc, go, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [naturals' _ (by decide)]
    all_goals first | exact st.mat | exact st.coeff | exact st.out_ | exact st.scratch |
      exact st.width | exact st.left | exact st.zero | exact st.one
  have keep (j) (hj : 9*d+3 ≤ j) : u.fields j = s.fields j := by
    simpa only [entry] using frame j (.inr (by omega)) (.inr (by omega)) (by omega) (by omega)
  have placed : Placed P (e+68) (dotCode (e+68)) := by
    simpa [deterministic, rowMultiplyCode_length] using dotLoc
  obtain ⟨k, z, path, done_, highRegs, vals, exterior, ops, space⟩ :=
    dot_sweep P (e+68) src coef (3*d+1) temp d h (fun i j => (powers i).coeff j)
      (fun i => g.coeff (row*h+i)) u placed st'
      (fun i hi j hj => (keep _ (by omega)).trans (rows i hi j hj))
      (fun i hi => (keep _ (by omega)).trans (weights i hi))
      (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) tm tc
  have outcome := RadicalProduct.advance_path I path (t := t + rowMultiplyFuel d) rfl
  refine ⟨rowMultiplyFuel d + k, ?_⟩
  dsimp only
  rw [← Nat.add_assoc, outcome]
  refine ⟨done_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simpa [data j hj, u, blockPolynomial, Polynomial.coeff_C_mul] using vals j hj
  · intro j hj ne
    exact (exterior j (.inr (by omega)) ne).trans (keep j hj)
  · intro j hj
    exact (exterior _ (.inl (by omega)) (by omega)).trans
      ((frame _ (.inl (by omega)) (.inl (by omega)) (by omega) (by omega)).trans (entry ▸ base j hj))
  · intro j hj
    exact (exterior _ (.inl (by omega)) (by omega)).trans
      ((frame _ (.inl (by omega)) (.inl (by omega)) (by omega) (by omega)).trans (entry ▸ modulus j hj))
  · intro j hj
    exact (exterior _ (.inr (by omega)) (by omega)).trans (cleared j hj)
  · intro i hi safe
    exact (highRegs i safe).trans (naturals' i hi)
  · rw [ops]
    rw [entry] at charge
    change u.fieldOps = s.fieldOps + 4*d*d at charge
    rw [charge]
  · rw [entry] at room
    change u.fieldSpace ≤ max s.fieldSpace (9*d+3) at room
    exact space.trans (by omega)

end ANTLocal.Ch20.FastFactor
end
