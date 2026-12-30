/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalOrthogonal
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPoint
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordProjection

/-! Evaluate the columns of a supplied matrix product. Each table entry
charges its row-column dot product including rational normalization. -/
namespace FlatnessBits.WordBasisColumns
open Polynomial FractionRows EncodingSize Conforti96 Conforti96.RationalOrthogonal
open scoped Matrix
variable {n : ℕ} (B : RationalBasis n) (U : Change n)

def entry (j i : Fin n) := dot (B.basisMatrix i) (WordPoint.input (U.col j))

def run : Option (Table n × ℕ) :=
  FractionValue.tabulate n fun j ↦
    FractionValue.tabulate n fun i ↦ ReducedValue.eval (entry B U j i)

def cost := ∑ j, ∑ i, ReducedValue.cost (entry B U j i)

theorem value (j i : Fin n) :
    FractionExpr.val (entry B U j i) = columns B U j i := by
  rw [entry, dot_val]
  rfl

theorem execution : run B U = some (columns B U,cost B U) := by
  unfold run cost
  apply FractionValue.tabulate_spec
  intro j
  apply FractionValue.tabulate_spec
  intro i
  rw [ReducedValue.execution,value]

def size := B.encodingSize + RestoreSize.matrixSize U

theorem entry_weight (j i : Fin n) :
    FractionExpr.weight (entry B U j i) ≤ 4 + 10*size B U := by
  have hb : rationalVector (B.basisMatrix i) ≤ B.encodingSize := by
    rw [RationalBasis.encodingSize_eq_sum,rationalVector_eq_sum]
    exact Finset.single_le_sum (f := fun k ↦ ∑ l, EncodingSize.rational (B.basisMatrix k l))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hu : integerVector (U.col j) ≤ RestoreSize.matrixSize U := by
    rw [integerVector_eq_sum,RestoreSize.matrixSize]
    exact Finset.sum_le_sum fun k _ ↦ RestoreSize.entry_size (U k) j
  have hc := WordPoint.cast_size (U.col j)
  have hn := vector_size_ge (B.basisMatrix i)
  rw [entry,dot_weight,size]
  omega

noncomputable def envelope : Polynomial ℕ :=
  X * (ReducedValue.limit.comp (4+10*X) + 2*(4+10*X))

theorem bound : cost B U + (∑ j, rationalVector (columns B U j)) ≤
    envelope.eval (size B U) := by
  have hcount : n*n ≤ size B U := by
    have h : (∑ _j : Fin n, ∑ _i : Fin n, 1) ≤ RestoreSize.matrixSize U := by
      apply Finset.sum_le_sum
      intro j _
      rw [integerVector_eq_sum]
      apply Finset.sum_le_sum
      intro i _
      simp [EncodingSize.integer_eq]
    simp at h
    exact h.trans (Nat.le_add_left _ _)
  let w := 4+10*size B U
  let b := ReducedValue.limit.eval w + 2*w
  have he : envelope.eval (size B U) = size B U * b := by
    simp only [envelope,eval_mul,eval_add,eval_comp,eval_ofNat,eval_X,w,b]
  rw [he,cost,← Finset.sum_add_distrib]
  apply le_trans _ (Nat.mul_le_mul_right b hcount)
  rw [mul_assoc]
  suffices (∑ j, ((∑ i, ReducedValue.cost (entry B U j i)) + rationalVector (columns B U j))) ≤
      ∑ _j : Fin n, ∑ _i : Fin n, b by simpa using this
  apply Finset.sum_le_sum
  intro j _
  rw [rationalVector_eq_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := entry_weight B U j i
  rw [← value]
  exact Nat.add_le_add ((ReducedValue.bound _).trans (evalMono _ h))
    ((VertexLength.reduced_size _).trans (Nat.mul_le_mul_left _ h))

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (U : Change d),
    ∃ t, run B U = some (columns B U,t) ∧
    t + (∑ j, rationalVector (columns B U j)) ≤ p.eval (B.encodingSize + RestoreSize.matrixSize U) :=
  ⟨envelope, fun B U ↦ ⟨_, execution B U, bound B U⟩⟩

end FlatnessBits.WordBasisColumns
