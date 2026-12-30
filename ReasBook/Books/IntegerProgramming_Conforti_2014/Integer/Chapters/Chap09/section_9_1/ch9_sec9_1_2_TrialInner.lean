/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialBits

namespace FlatnessBits.TrialInner
open Binary BitRoutine VertexQuotient TrialBits
open RowFamily (record address addressed)
open RowBounded (both and_bits)
open scoped Matrix
attribute [local irreducible] GaugeProduct.difference SimplexRows.dot TrialBits.le
variable {m n : ℕ}
variable (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)

def coeff (k : Fin n) := address.seq (RowAccess.cell k)
def slack := GaugeProduct.difference (address.seq (IntegerRows.rhs n))
  (SimplexRows.dot coeff (fun k => literal (a k)))
def component (j : Fin n) :=
  SimplexRows.dot coeff (fun k => literal (Checked.shapeInverse C k j))
def row := both (TrialBits.le (literal 0) (slack a))
  (TrialBits.le (SimplexRows.dot (component C) (component C)) (sqr (slack a)))
def routine := both (bit (decide (C.det ≠ 0)))
  ((RowFamily.listing n).seq (every (row C a)))

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m)
def good :=
  let F := A * Checked.shapeInverse C
  let s := b - A *ᵥ a
  decide (0 ≤ s i ∧ F i ⬝ᵥ F i ≤ s i ^ 2)

theorem read (k : Fin n) : (coeff k).Emits (record (system A b) i) (rational (A i k)) :=
  chain (addressed _ _) (RowAccess.cell_spec A b i k)

theorem margin : (slack a).Emits (record (system A b) i) (rational ((b - A *ᵥ a) i)) :=
  GaugeProduct.minus (chain (addressed _ _) (IntegerRows.right A b i))
    (SimplexRows.evaluated _ _ (A i) a (read A b i) (fun _ => constantQ _ _))

theorem transformed (j : Fin n) : (component C j).Emits (record (system A b) i)
    (rational ((A * Checked.shapeInverse C) i j)) :=
  SimplexRows.evaluated _ _ (A i) (fun k => Checked.shapeInverse C k j)
    (read A b i) (fun _ => constantQ _ _)

theorem verified : (row C a).Emits (record (system A b) i) [good C a A b i] := by
  have hs := margin a A b i
  have ht := transformed C A b i
  have h := SimplexRows.evaluated _ _ _ _ ht ht
  have eq (P Q : Prop) [Decidable P] [Decidable Q] : decide (P ∧ Q) = (decide P && decide Q) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [good,eq]
  exact and_bits (TrialBits.compare (constantQ 0 _) hs) (TrialBits.compare h (squared hs))

theorem emitted : (routine C a).Emits (system A b) [InnerTest.check A b C a] := by
  have he := chain (RowFamily.listed A b)
    (TrialBits.all (record (system A b)) (List.finRange m) (good C a A b) (verified C a A b))
  have e : InnerTest.check A b C a =
      (decide (C.det ≠ 0) && (List.finRange m).all (good C a A b)) := by
    apply Bool.eq_iff_iff.mpr
    simp [InnerTest.check,List.all_eq_true,good]
  rw [e]
  exact and_bits (value _ _) he

end FlatnessBits.TrialInner
