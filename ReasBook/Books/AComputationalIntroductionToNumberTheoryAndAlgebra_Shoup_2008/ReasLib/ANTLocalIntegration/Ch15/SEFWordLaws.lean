/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFResidueLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFPhysicalAttempt
import Mathlib.Tactic

/-! Identify the successful binary words in each physical attempt, exactly,
with the positive residue pairs or roots in the source experiment. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFResidues
open AntStatements.Ch15
open SEFProduct (acceptPair)
attribute [local instance] Classical.propDecidable

abbrev firstWords (w n y : ℕ) := {p : Fin (2^w) × Fin (2^w) // acceptPair p.1.val p.2.val n y}
abbrev nextWords (w n y d : ℕ) := {a : Fin (2^w) // acceptPair a.val d n y}

theorem smooth_equiv (y m : ℕ) : ANTLocal.SmoothRelations.Smooth y m ↔ sourceSEFSmooth y m := by
  constructor
  · rintro ⟨pos,h⟩
    exact ⟨pos,fun p mem=>(h p (Nat.mem_primeFactors.mp mem).1 (Nat.mem_primeFactors.mp mem).2.1)⟩
  · rintro ⟨pos,h⟩
    exact ⟨pos,fun p prime dvd=>h p (Nat.mem_primeFactors.mpr ⟨prime,dvd,pos.ne'⟩)⟩

theorem value {n : ℕ} [NeZero n] (a d : ZMod n) :
    (a^2*d).val = a.val*a.val%n*d.val%n := by simp [pow_two,ZMod.val_mul]

def firstWordEquiv (w n y : ℕ) [NeZero n] (bound : n ≤ 2^w) :
    firstWords w n y ≃ RawPairs n y where
  toFun p := ⟨(p.val.1.val, p.val.2.val),by
    have h:=p.property
    change sourceSEFSmooth y (((p.val.1.val:ZMod n)^2*(p.val.2.val:ZMod n)).val)
    rw [value,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt h.1,Nat.mod_eq_of_lt h.2.1]
    exact (smooth_equiv ..).mp h.2.2⟩
  invFun p := ⟨(⟨p.val.1.val,p.val.1.val_lt.trans_le bound⟩,⟨p.val.2.val,p.val.2.val_lt.trans_le bound⟩),
    p.val.1.val_lt,p.val.2.val_lt,(smooth_equiv ..).mpr (by simpa only [←value] using (show sourceSEFSmooth y (p.val.1^2*p.val.2).val from p.property))⟩
  left_inv p := Subtype.ext (Prod.ext (Fin.ext ((ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt p.property.1)))
    (Fin.ext ((ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt p.property.2.1))))
  right_inv p := Subtype.ext (Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _))

def nextWordEquiv (w n y : ℕ) [NeZero n] (bound : n ≤ 2^w) (d : (ZMod n)ˣ) :
    nextWords w n y d.val.val ≃ RawAt n y d where
  toFun p := ⟨p.val.val,by
    have h:=p.property
    change sourceSEFSmooth y (((p.val.val:ZMod n)^2*d.val).val)
    rw [value,ZMod.val_natCast,Nat.mod_eq_of_lt h.1]
    exact (smooth_equiv ..).mp h.2.2⟩
  invFun p := ⟨⟨p.val.val,p.val.val_lt.trans_le bound⟩,p.val.val_lt,d.val.val_lt,(smooth_equiv ..).mpr (by simpa only [←value] using (show sourceSEFSmooth y (p.val^2*d.val).val from p.property))⟩
  left_inv p := Subtype.ext (Fin.ext ((ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt p.property.1)))
  right_inv p := Subtype.ext (ZMod.natCast_zmod_val _)

private theorem send_uniform {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (e : X ≃ Y) :
    (PMF.uniformOfFintype X).map e = PMF.uniformOfFintype Y := by
  classical
  ext y
  rw [PMF.map_apply, PMF.uniformOfFintype_apply]
  simp_rw [PMF.uniformOfFintype_apply,show ∀ x, (y=e x) ↔ e.symm y=x from fun x => e.symm_apply_eq.symm]
  rw [tsum_ite_eq',Fintype.card_congr e]

theorem firstWord_law (w n y : ℕ) [NeZero n] (bound : n ≤ 2^w) (hv : SourceSEFValid n y) :
    letI : Fintype (firstWords w n y) := Fintype.ofFinite _
    letI : Nonempty (firstWords w n y) := ((firstWordEquiv w n y bound).trans (firstEquiv hv)).symm.nonempty_congr.mp (nonemptyPair hv)
    (PMF.uniformOfFintype (firstWords w n y)).map (fun p => (firstEquiv hv (firstWordEquiv w n y bound p)).val) =
      sourceSEFFirstRelation (sourceSEFSmoothUnits n y) (sourceSEFSmoothUnits_nonempty n y hv.1) := by
  letI : Fintype (firstWords w n y) := Fintype.ofFinite _
  letI : Nonempty (RawPairs n y) := (firstEquiv hv).symm.nonempty_congr.mp (nonemptyPair hv)
  letI : Nonempty (firstWords w n y) := (firstWordEquiv w n y bound).symm.nonempty_congr.mp inferInstance
  change (PMF.uniformOfFintype (firstWords w n y)).map ((fun p => (firstEquiv hv p).val) ∘ firstWordEquiv w n y bound)=_
  rw [← PMF.map_comp,send_uniform]
  exact first_pair_law hv

theorem nextWord_law (w n y : ℕ) [NeZero n] (bound : n ≤ 2^w) (hv : SourceSEFValid n y)
    (d : SourceSEFPositiveShift (sourceSEFSmoothUnits n y)) :
    letI : Fintype (nextWords w n y d.val.val.val) := Fintype.ofFinite _
    letI : Nonempty (nextWords w n y d.val.val.val) :=
      ((nextWordEquiv w n y bound d.val).trans (fixedEquiv hv d.val)).symm.nonempty_congr.mp (nonemptyFixed d)
    (PMF.uniformOfFintype (nextWords w n y d.val.val.val)).map (fun p => (fixedEquiv hv d.val (nextWordEquiv w n y bound d.val p)).val) =
      sourceSEFConditionalAlpha (sourceSEFSmoothUnits n y) d := by
  letI : Fintype (nextWords w n y d.val.val.val) := Fintype.ofFinite _
  letI : Nonempty (RawAt n y d.val) := (fixedEquiv hv d.val).symm.nonempty_congr.mp (nonemptyFixed d)
  letI : Nonempty (nextWords w n y d.val.val.val) := (nextWordEquiv w n y bound d.val).symm.nonempty_congr.mp inferInstance
  change (PMF.uniformOfFintype (nextWords w n y d.val.val.val)).map (((fun p => (fixedEquiv hv d.val p).val) ∘ nextWordEquiv w n y bound d.val))=_
  rw [← PMF.map_comp,send_uniform]
  exact fixed_root_law hv d
end ANTLocal.Ch15.SEFResidues
