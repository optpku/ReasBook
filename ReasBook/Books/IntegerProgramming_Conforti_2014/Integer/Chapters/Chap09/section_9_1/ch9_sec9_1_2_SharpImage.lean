/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedChapterNine

namespace FlatnessBits.SharpImage
open Binary BitRoutine Columns VertexQuotient FlatnessGeometry FromReduction Polynomial
open RowArithmetic (gather gathered)
open GraphJoin (together concat erase)
open scoped Matrix
attribute [local irreducible] VertexDeterminant.coordinate SharpProgram.routine
variable {n : ℕ}

def table (n : ℕ) : VertexDeterminant.Table n := Matrix.of GaugeCheck.matrix
def entry (i j : Fin n) := VertexDeterminant.coordinate (table n)
  (fun k => literal ((1 : Shape n) k j)) i

def invert (n : ℕ) := together (together (TrialTransport.header n)
  (gather (fun i : Fin n => VertexFields.plain (entry i)) (List.finRange n)))
  (VertexFields.plain (GaugeCheck.center (n := n)))

variable (C : Shape n) (a : Fin n → ℚ)

theorem read : VertexDeterminant.Reads (table n) (system C a) C :=
  fun i j => chain (AttachWord.emits _ _) (RowAccess.cell_spec C a i j)

theorem evaluated (hc : IsUnit C.det) (i j : Fin n) :
    (entry i j).Emits (system C a) (rational (C⁻¹ i j)) := by
  have hr := VertexDeterminant.solved (table n) C (read C a)
    (fun k => literal ((1 : Shape n) k j)) (fun k => (1 : Shape n) k j)
    (fun k => constantQ ((1 : Shape n) k j) (system C a)) hc i
  rw [Checked.inverse_q C hc] at hr
  change (entry i j).Emits (system C a) (rational ((C⁻¹ * 1) i j)) at hr
  rw [mul_one] at hr
  exact hr

theorem converted (hc : IsUnit C.det) :
    (invert n).Emits (system C a) (system C⁻¹ a) := by
  have he : erase.Emits (system C a) [] := ⟨1,rfl⟩
  have hh : (TrialTransport.header n).Emits (system C a) (natural n ++ natural n) := by
    simpa only [List.append_nil] using chain he (AttachWord.emits (natural n ++ natural n) [])
  conv => rhs; rw [system,List.ofFn_eq_map,List.flatMap_map]
  exact concat (concat hh (gathered _ _ _ (fun i =>
    VertexFields.packed _ _ (evaluated C a hc i))))
    (VertexFields.packed _ _ (GaugeCheck.centered C a))

def routine (n : ℕ) (p : Polynomial ℕ) := (invert n).seq (SharpProgram.routine n p)

theorem measured : ∃ p : Polynomial ℕ, ∀ d : ℕ, ∃ q : Polynomial ℕ,
    ∀ (M : Shape d) (b : Fin d → ℚ), IsUnit M.det →
    ∃ (c : Cert (rational_ellipsoid M b)) (t : ℕ),
      IndexedCode.compute (routine d p) (system M b) = some (encodeSharp c,t) ∧
      (encodeSharp c).length < t ∧ t ≤ q.eval (rational_linear_system_encoding_size M b) := by
  obtain ⟨p,hp⟩ := PrintedFuel.exists_size
  refine ⟨p,?_⟩
  intro d
  obtain ⟨q,hq⟩ := (routine d p).textbook d
  refine ⟨q,?_⟩
  intro M b hm
  rw [image_eq_E_inv hm]
  obtain ⟨c,h⟩ := SharpProgram.emitted hp M⁻¹ b (Matrix.isUnit_nonsing_inv_det M hm)
  obtain ⟨t,ht,hl,hb⟩ := hq M b _ (chain (converted M b hm) h)
  exact ⟨c,t,by rw [IndexedCode.compute,IndexedCode.exact_run,ht],hl,hb⟩

end FlatnessBits.SharpImage
