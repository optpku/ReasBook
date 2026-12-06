/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableDecode
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusTables
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial EdFComplexity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Compute all degree classes from the input polynomial. One initial
Frobenius power supplies both tables, and the sweep decodes their exact order. -/
noncomputable def composedDdf (f : F[X]) : List (F[X] × ℕ) :=
  let m := f.natDegree.sqrt + 2
  let xq := X ^ Fintype.card F %ₘ f
  sweepTableOutput m f.natDegree f (composeTables f xq m)

theorem composedDdf_correct (f : F[X]) (hm : f.Monic) (hs : Squarefree f) (hd : 0 < f.natDegree) :
    distinctDegreeDecomposition f (composedDdf f) := by
  let D : DdfLoop F := ⟨f, hm, hs, hd⟩
  let m := f.natDegree.sqrt + 2
  let xq : F[X] := X ^ Fintype.card F %ₘ f
  let b := composeTables f xq m
  have seed : AdjoinRoot.mk f xq = AdjoinRoot.root f ^ Fintype.card F := by
    rw [show xq = X ^ Fintype.card F %ₘ f by rfl, AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _),
      map_pow, AdjoinRoot.mk_X]
  obtain ⟨size, _, values⟩ := composeTables_spec f xq hm m seed
  have size' : b.length = (babyGiantExponents m).length := size
  have values' : b.map (AdjoinRoot.mk f) =
      (babyGiantExponents m).map (fun i => AdjoinRoot.root f ^ (Fintype.card F ^ i)) := values
  have cover := sqrt_table_length f.natDegree
  apply sweepTableOutput_correct D b cover.1 cover.2.1 size'
  intro i
  change AdjoinRoot.mk f (b.get i) = AdjoinRoot.root f ^ (Fintype.card F ^ ((babyGiantExponents m)[i.val]?.getD 0))
  have hi : i.val < (babyGiantExponents m).length := size' ▸ i.isLt
  have eq := congrArg (fun xs : List (AdjoinRoot f) => xs[i.val]?) values'
  simpa only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Option.some.injEq,
    List.get_eq_getElem] using eq

end ANTLocal.Ch20.FastFactor
end
