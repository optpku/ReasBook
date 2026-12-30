/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisState

/-! Reading a state into separate framed fields is measured on that state.
The sum below covers exactly the input tapes of the textbook rounds. -/
namespace FlatnessBits.AxisReadCost
open Polynomial Columns PrintedHistory PrintedTermination AxisCost
open SharpState (state)
open AxisState (table)
attribute [local irreducible] AxisState.all AxisMatrix.matrixBits AxisMatrix.rhsBits
variable {n : ℕ}

theorem rectangular :
    ∃ p : Polynomial ℕ, ∀ {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℚ) (b : Fin r → ℚ),
    ∃ t u, Trace AxisMatrix.matrixBits (system A b)
        (VertexTuples.blocks fun i => VertexFields.point (A i)) t ∧
      Trace AxisMatrix.rhsBits (system A b) (VertexFields.point b) u ∧
      t + u ≤ p.eval (rational_linear_system_encoding_size A b + d.size) ∧
      (IsCompact (rational_matrix_polyhedron A b) →
        t + u ≤ p.eval (rational_linear_system_encoding_size A b)) := by
  obtain ⟨p,hp⟩ := AxisMatrix.matrixBits.polynomial
  obtain ⟨q,hq⟩ := AxisMatrix.rhsBits.polynomial
  refine ⟨(p + q).comp (7 * X + 2),?_⟩
  intro r d A b
  obtain ⟨t,ht,bt⟩ := exact_steps (AxisMatrix.matrix_ok A b)
  obtain ⟨u,hu,bu⟩ := exact_steps (AxisMatrix.rhs_ok A b)
  have h (l : ℕ) (hl : (system A b).length ≤ 7 * l + 2) :
      t + u ≤ ((p + q).comp (7 * X + 2)).eval l := by
    have e : (7 * X + 2 : Polynomial ℕ).eval l = 7 * l + 2 := by simp
    rw [eval_comp,e]
    refine le_trans ?_ (evalMono (p + q) hl)
    rw [eval_add,hp,hq]
    exact Nat.add_le_add bt bu
  refine ⟨t,u,ht,hu,h _ ?_,fun hc => h _ (compact_size_bound A b hc)⟩
  have := (size_bounds A b).2
  omega

variable (B : RationalBasis n) (a : Fin n → ℚ)

def source (i : ℕ) := state (atRound B 1 i) B.basisMatrix a
def output (i : ℕ) := table (atRound B 1 i) B.basisMatrix a

section
variable {r : BitRoutine} {x y : Bits} (h : r.Emits x y)

include h in
theorem succeeds : (IndexedCode.compute r x).isSome := by
  obtain ⟨t,ht,_⟩ := IndexedCode.measured h
  rw [ht]
  rfl

def duration := ((IndexedCode.compute r x).get (succeeds h)).2

theorem timed : Trace r x y (duration h) ∧ duration h ≤ r.fuel x.length := by
  obtain ⟨t,ht,hb⟩ := exact_steps h
  have he : duration h = t :=
    congrArg Prod.snd (Option.get_of_eq_some (succeeds h) ht.1)
  rw [he]
  exact ⟨ht,hb⟩

end

def steps (i : ℕ) := duration (AxisState.read (atRound B 1 i) B.basisMatrix a)

theorem actual (i : ℕ) :
    Trace AxisState.all (source B a i) (output B a i) (steps B a i) ∧
    steps B a i ≤ AxisState.all.fuel (source B a i).length :=
  timed (AxisState.read (atRound B 1 i) B.basisMatrix a)

theorem uniform : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (M : RationalBasis d) (v : Fin d → ℚ),
    (∑ i ∈ Finset.range (index M), steps M v i) ≤
      p.eval (rational_linear_system_encoding_size M.basisMatrix v) := by
  obtain ⟨p,hp⟩ := PrintedStateSize.width
  obtain ⟨q,hq⟩ := iterations
  obtain ⟨r,hr⟩ := AxisState.all.polynomial
  refine ⟨q * r.comp p,?_⟩
  intro d M v
  have hm : M.encodingSize ≤ rational_linear_system_encoding_size M.basisMatrix v :=
    Nat.le_add_right _ _
  have he (i : ℕ) : steps M v i ≤
      r.eval (p.eval (rational_linear_system_encoding_size M.basisMatrix v)) := by
    apply (actual M v i).2.trans
    rw [← hr]
    exact evalMono _ (hp M v i)
  rw [eval_mul,eval_comp]
  refine (Finset.sum_le_sum (s := Finset.range (index M)) (fun i _ => he i)).trans ?_
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((hq M).trans (evalMono q hm))

end FlatnessBits.AxisReadCost
