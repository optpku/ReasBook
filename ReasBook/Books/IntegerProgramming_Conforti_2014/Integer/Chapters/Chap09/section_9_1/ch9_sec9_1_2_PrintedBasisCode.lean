/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpImage

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_1_theorem_9_6.Small

namespace FlatnessBits.PrintedBasisCode
open Binary BitRoutine Conforti96 Columns Polynomial
open RowArithmetic (gather gathered)
open GraphJoin (together concat erase)
open Stream (data)
attribute [local irreducible] PrintedFuel.routine SharpColumn.transformed
variable {n : ℕ}

def prepare (n : ℕ) := together MatrixCommit.copyBits
  (erase.seq (AttachWord.routine (rationals (0 : Fin n → ℚ))))

theorem prepared (M : Shape n) : (prepare n).Emits (data M) (system M 0) := by
  have he : erase.Emits (data M) [] := ⟨1,rfl⟩
  have hh : (erase.seq (AttachWord.routine (rationals (0 : Fin n → ℚ)))).Emits
      (data M) (rationals (0 : Fin n → ℚ)) := by
    simpa only [List.append_nil] using chain he (AttachWord.emits (rationals (0 : Fin n → ℚ)) [])
  exact concat (MatrixCommit.copy_spec _) hh

def output (n : ℕ) := together (TrialTransport.header n)
  (gather (fun i => VertexFields.plain
    (SharpColumn.transformed (SharpState.shape n) (SharpState.load n) i)) (List.finRange n))

theorem written (M : Shape n) (V : ZMatrix n) :
    (output n).Emits (SharpState.state V M 0) (data (change M V)) := by
  let xs := SharpState.state V M 0
  have he : erase.Emits xs [] := ⟨1,rfl⟩
  have hh : (TrialTransport.header n).Emits xs (natural n ++ natural n) := by
    simpa only [List.append_nil] using chain he (AttachWord.emits (natural n ++ natural n) [])
  have ht := SharpColumn.changed _ _ M V (SharpState.read V M 0) (SharpState.loaded V M 0)
  rw [data,List.ofFn_eq_map,List.flatMap_map]
  exact concat hh (gathered _ _ _ (fun i => VertexFields.packed _ _ (ht i)))

def routine (n : ℕ) (p : Polynomial ℕ) :=
  (prepare n).seq ((PrintedFuel.routine n p).seq (output n))

/-- The source and target tapes here contain just the rational basis matrices.
This uses the printed squared-length condition, with no assertion of the stronger variant. -/
theorem measured : ∃ p : Polynomial ℕ, ∀ d : ℕ, ∃ q : Polynomial ℕ, ∀ B : RationalBasis d,
    ∃ V s t, ∃ hv : IsUnit (Matrix.det (V : Change d)),
      PrintedRun.run B = some (V,s) ∧ s < PrintedRun.limit B ∧
      FlatnessTransference.PrintedReduced (B.basisAfterUnimodular V hv) ∧
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range (B.basisAfterUnimodular V hv)) ∧
      IndexedCode.compute (routine d p) (data B.basisMatrix) =
        some (data (change B.basisMatrix V),t) ∧
      (data (change B.basisMatrix V)).length < t ∧ t ≤ q.eval B.encodingSize := by
  obtain ⟨p,hp⟩ := PrintedFuel.exists_size
  refine ⟨p,?_⟩
  intro d
  obtain ⟨q,hq⟩ := (routine d p).polynomial
  refine ⟨q.comp (14*X+5),?_⟩
  intro B
  obtain ⟨V,s,hv,he,hl,hs,hf,hg⟩ := PrintedRun.finished B
  have hu : (routine d p).Emits (data B.basisMatrix) (data (change B.basisMatrix V)) :=
    chain (prepared B.basisMatrix) (chain (PrintedFuel.emitted hp B 0 he) (written _ V))
  obtain ⟨t,ht,hw,hb⟩ := IndexedCode.measured hu
  refine ⟨V,s,t,hv,he,hl,⟨hs,hf⟩,hg,ht,hw,hb.trans ?_⟩
  rw [← hq,eval_comp]
  apply evalMono
  have h := Conforti96.Small.charge_bound B
  unfold Conforti96.Small.charge at h
  simp only [eval_add,eval_mul,eval_X,eval_ofNat]
  omega

end FlatnessBits.PrintedBasisCode
