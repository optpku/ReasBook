/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisProduct

/-! An inverse accompanying a candidate ellipsoid must be checked, even
when the input polytope has no rows. No determinant is supplied as advice. -/
namespace FlatnessBits.AxisInverse
open Binary BitRoutine FieldOps GraphJoin AxisProduct Polynomial
open VertexQuotient (literal constantQ)
open FieldBranch (branch selected)
open FieldOffset (query)
open AxisFold (every verified)
attribute [local irreducible] AxisProduct.entry AxisFold.every GaugeProduct.difference
variable {n : ℕ}

def reverseFrame : BitRoutine :=
  ⟨InputEquality.frameCode, fun l => 5 * l + 4, ⟨5 * X + 4, by intro l; simp⟩⟩

def sameIndex := (together (drop.seq (peek.seq reverseFrame)) peek).seq AxisIdentity.equal

theorem compare (s : Bits) (i j : Fin n) :
    sameIndex.Emits (query j.val i.val s) [decide (i = j)] := by
  have h : reverseFrame.Emits i.val.bits (frame i.val.bits.reverse) :=
    ⟨_,InputEquality.framed _⟩
  have he := FrameReverse.compare_spec i.val.bits j.val.bits
  have eq : i.val.bits = j.val.bits ↔ i = j := by
    constructor
    · intro e
      have hh : natural i.val = natural j.val := by rw [natural,natural,e]
      have hr := readNat_natural i.val []
      rw [hh,readNat_natural] at hr
      exact Fin.ext (Prod.mk.inj (Option.some.inj hr)).1.symm
    · rintro rfl
      rfl
  rw [show decide (i.val.bits = j.val.bits) = decide (i = j) from decide_eq_decide.mpr eq] at he
  rw [query,FramePair.natural_frame,FramePair.natural_frame]
  refine chain (concat (chain (dropped _ _) (chain (peeked _ _) h)) (peeked _ _)) ?_
  exact from_solver (a:=AxisIdentity.equal) (p:=FrameReverse.compareSolver) rfl
    (by intro l; simp [AxisIdentity.equal,FrameReverse.compareSolver]) he

def expected := sameIndex.seq (branch (literal 0) (literal 1))

theorem expected_ok (s : Bits) (i j : Fin n) :
    expected.Emits (query j.val i.val s) (rational ((1 : Matrix (Fin n) (Fin n) ℚ) i j)) := by
  refine chain (compare s i j) ?_
  rw [Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h,decide_eq_true h]
    exact selected _ _ true (constantQ _ _)
  · rw [if_neg h,decide_eq_false h]
    exact selected _ _ false (constantQ _ _)

def equal (f g : BitRoutine) := (GaugeProduct.difference f g).seq
  (VertexQuotient.nonzero.seq VertexFeasible.flip)

theorem compared {s : Bits} {x y : ℚ} {f g : BitRoutine}
    (hx : f.Emits s (rational x)) (hy : g.Emits s (rational y)) :
    (equal f g).Emits s [decide (x = y)] := by
  have hh := chain (GaugeProduct.minus hx hy)
    (chain (VertexQuotient.checked _) (VertexFeasible.flipped _))
  simpa only [equal,← decide_not,ne_eq,not_not,sub_eq_zero] using hh

def routine := every rowCount (every rowDim (equal entry expected))

theorem emitted (M D : Matrix (Fin n) (Fin n) ℚ) (c a : Fin n → ℚ) :
    routine.Emits (packet M c D a) [decide (M * D = 1)] := by
  have he : M * D = 1 ↔ ∀ i j, (M * D) i j = (1 : Matrix (Fin n) (Fin n) ℚ) i j :=
    ⟨fun h i j => by rw [h],fun h => Matrix.ext h⟩
  rw [decide_eq_decide.mpr he]
  exact verified (rows M c D a) _ (fun i => verified (columns M c D a i) _
    (fun j => compared (product M c D a i j) (expected_ok _ i j)))

end FlatnessBits.AxisInverse
