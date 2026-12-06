/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFExtraction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFValidCollection
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFWordLaws
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open SEFProduct SEFResidues
open AntStatements.Ch15 AntStatements.Ch15.SEFParityRows
attribute [local instance] Classical.propDecidable

def natUnit (n a:ℕ):(ZMod n)ˣ:=if h:IsUnit (a:ZMod n) then h.unit else 1
theorem natUnit_good {n a:ℕ} (h:IsUnit (a:ZMod n)):(natUnit n a).val=(a:ZMod n):=by rw [natUnit,dif_pos h];exact h.unit_spec
theorem recover_unit {n:ℕ} [NeZero n] (a:(ZMod n)ˣ):natUnit n a.val.val=a:=by
  apply Units.ext
  exact (natUnit_good (by rw [ZMod.natCast_zmod_val];exact a.isUnit)).trans (ZMod.natCast_zmod_val _)

def recovered {n:ℕ} (y:ℕ) (H:List ℕ) (i:bookRows y):(ZMod n)ˣ:=natUnit n (H.getD i.val 0)
def rawOutput {n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (d:ℕ) (H:List ℕ):ℤ:=
  sourceSEFFactorOrFailure n (relationGamma valid (natUnit n d) (recovered y H))

theorem output_on_units {n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (D:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ):
    rawOutput valid D.val.val (List.ofFn (fun i=>(r i).val.val))=sourceSEFFactorOrFailure n (relationGamma valid D r):=by
  have recover:recovered y (List.ofFn (fun i=>(r i).val.val))=r:=by
    funext i
    simp only [recovered,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some,recover_unit]
  rw [rawOutput,recover_unit,recover]

theorem source_pair {n y a d:ℕ} [NeZero n] (valid:SourceSEFValid n y) (h:acceptPair a d n y):
    (natUnit n a).val.val=a  ∧  (natUnit n d).val.val=d  ∧  (natUnit n a)^2*(natUnit n d)∈sourceSEFSmoothUnits n y:=by
  have smooth:sourceSEFSmooth y (((a:ZMod n)^2*(d:ZMod n)).val):=by
    rw [value,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt h.1,Nat.mod_eq_of_lt h.2.1];exact (smooth_equiv ..).mp h.2.2
  obtain ⟨ua,ud⟩:=accepted_units valid (a:ZMod n) (d:ZMod n) smooth
  refine ⟨?_,?_,(accept_iff ..).mp ?_⟩
  · rw [natUnit_good ua,ZMod.val_natCast,Nat.mod_eq_of_lt h.1]
  · rw [natUnit_good ud,ZMod.val_natCast,Nat.mod_eq_of_lt h.2.1]
  · rw [natUnit_good ua,natUnit_good ud];exact smooth

theorem recovered_spec {n y d:ℕ} [NeZero n] (valid:SourceSEFValid n y) (H:List ℕ) (full:H.length=rowCount y) (h:GoodRows n y d H):
    (natUnit n d).val.val=d  ∧
    ( ∀ i:Fin (rowCount y),H[i.val]'(full.symm ▸ i.isLt)=(recovered (n:=n) y H (i.cast (rowCount_eq y))).val.val)  ∧
     ∀  i:bookRows y,(recovered (n:=n) y H i)^2*(natUnit n d)∈sourceSEFSmoothUnits n y:=by
  have pos:0 < H.length:=by rw [full];dsimp [rowCount];omega
  have head:=source_pair valid (h H[0] (List.getElem_mem pos))
  refine ⟨head.2.1,?_,?_⟩
  · intro i
    have hi:i.val < H.length:=full.symm ▸ i.isLt
    have word:=source_pair valid (h H[i.val] (List.getElem_mem hi))
    simpa only [recovered,Fin.val_cast,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using word.1.symm
  · intro i
    have hi:i.val < H.length:=by rw [full,rowCount_eq];exact i.isLt
    have word:=source_pair valid (h H[i.val] (List.getElem_mem hi))
    simpa only [recovered,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using word.2.2
end ANTLocal.Ch15.SEFCollection
