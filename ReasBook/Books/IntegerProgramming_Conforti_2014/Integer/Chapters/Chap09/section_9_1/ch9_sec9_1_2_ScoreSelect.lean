/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexProgram

namespace FlatnessBits.ScoreSelect
open Binary BitRoutine FieldOps GraphJoin RowProduct
open MatrixCommit (copyBits copy_spec)
open FieldBranch (branch tag selected tagged)
attribute [local irreducible] GaugeProduct.difference VertexConstraint.sign
variable {α : Type} (a : α → Bits) (v : α → ℚ) {f : BitRoutine}

def test (f : BitRoutine) :=
  (GaugeProduct.difference (peek.seq f) (drop.seq (peek.seq f))).seq VertexConstraint.sign

def better (x y : α) := if v x < v y then y else x

def merge (f : BitRoutine) := (together (test f) copyBits).seq
  (branch (BitRoutine.tail drop) drop)

def body (f : BitRoutine) := (together (drop.seq PortBatch.test) copyBits).seq
  (branch (tag false copyBits) (tag true (merge f)))

theorem checked (h : ∀ t, f.Emits (a t) (rational (v t))) (x y : α) (ys : List α) :
    (test f).Emits (items a (x::y::ys)) [decide (v x < v y)] := by
  have hx := chain (peeked (a x) (items a (y::ys))) (h x)
  have hy := chain (dropped (a x) (items a (y::ys)))
    (chain (peeked (a y) (items a ys)) (h y))
  have e := chain (GaugeProduct.minus hx hy) (VertexConstraint.negative _)
  simp only [sub_neg] at e
  exact e

theorem merged (h : ∀ t, f.Emits (a t) (rational (v t))) (x y : α) (ys : List α) :
    (merge f).Emits (items a (x::y::ys)) (items a (better v x y::ys)) := by
  refine chain (concat (checked a v h x y ys) (copy_spec _)) ?_
  unfold better
  by_cases e : v x < v y
  · rw [decide_eq_true e,if_pos e]
    exact selected _ _ true (dropped (a x) (items a (y::ys)))
  · rw [decide_eq_false e,if_neg e]
    exact selected _ _ false (second (a x) (dropped (a y) (items a ys)))

theorem sent (h : ∀ t, f.Emits (a t) (rational (v t))) (x y : α) (ys : List α) :
    (body f).Emits (items a (x::y::ys)) (true :: items a (better v x y::ys)) := by
  have he := chain (dropped (a x) (items a (y::ys))) (PortBatch.tested _)
  have hh : (items a (y::ys)).isEmpty = false := by
    simp only [items,List.flatMap_cons,Function.comp_apply]
    cases a y <;> rfl
  rw [hh] at he
  exact chain (concat he (copy_spec _)) (selected _ _ true (tagged true (merged a v h x y ys)))

theorem stop (g : BitRoutine) (w : Bits) :
    ((together (drop.seq PortBatch.test) copyBits).seq
      (branch (tag false copyBits) (tag true g))).Emits (frame w ++ []) (false :: frame w) := by
  have h := chain (dropped w []) (PortBatch.tested _)
  have hs : copyBits.Emits (frame w ++ []) (frame w) := by
    rw [List.append_nil]
    exact copy_spec _
  exact chain (concat h hs)
    (selected (tag false copyBits) (tag true g) false (tagged false (copy_spec _)))

theorem closed (f : BitRoutine) (x : α) :
    (body f).Emits (items a [x]) (false :: frame (a x)) := stop (merge f) (a x)

end FlatnessBits.ScoreSelect
