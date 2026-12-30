/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardRead

namespace FlatnessBits.Forward.Elim
open scoped Matrix
open FlatnessSupport BallGain Columns
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose AxisVisit.each AxisProduct.entry
  FieldOffset.cell FieldOffset.offset AxisInverse.sameIndex GaugeProduct.difference
  UpdateCode.totalDiv
variable {n : ℕ}

def square (h f g : BitRoutine) :=
  let c := h.seq InputAxis.binary
  together (together (together c c) (each h (each (FieldOps.drop.seq h) f))) (each h g)

theorem square_ok {s : Bits} {h f g : BitRoutine} (hn : h.Emits s (marks n))
    (D : Shape n) (x : Fin n → ℚ)
    (hf : ∀ i j : Fin n, f.Emits (query j.val i.val s) (rational (D i j)))
    (hg : ∀ i : Fin n, g.Emits (natural i.val ++ s) (rational (x i))) :
    (square h f g).Emits s (system D x) := by
  have hh := chain hn (InputAxis.encoded n)
  have hv : (each h g).Emits s (rationals x) := by
    rw [rationals,List.ofFn_eq_map,List.flatMap_map]
    exact each_spec hn _ hg
  have hr (i : Fin n) : (each (FieldOps.drop.seq h) f).Emits
      (natural i.val ++ s) (rationals (D i)) := by
    rw [rationals,List.ofFn_eq_map,List.flatMap_map]
    exact each_spec (chain (skip _ _) hn) _ (hf i)
  conv => rhs; rw [system,List.ofFn_eq_map,List.flatMap_map]
  exact concat (concat (concat hh hh) (each_spec hn _ hr)) hv

open RowDigit (combine)
attribute [local irreducible] square update
def seed := square InputAxis.height AxisInverse.expected offset
def prepareOne := combine InputAxis.height (combine (Driver.lit 0) (combine copyBits seed))
def change := square size update rhs
def trans := square InputAxis.height (swap.seq cell) offset
def multiply := square AxisProduct.rowCount AxisProduct.entry AxisProduct.rhs

variable (D : Shape n) (x : Fin n → ℚ) (X : Shape n) (r : Fin n)
local notation "Q" => packet D x X x
local notation "W" => natural (Fin.val r) ++ Q

theorem prepareOne_ok : prepareOne.Emits (system D x) (tape n 0 D x 1) := by
  have h := InputAxis.rows D x
  have he : seed.Emits (system D x) (system (1 : Shape n) x) :=
    square_ok h _ _ (AxisInverse.expected_ok _) (SystemOffsets.rhs D x)
  exact concat (chain h (framed _)) (concat (chain (Driver.lit_ok 0 _) (framed _))
    (concat (chain (copy_spec _) (framed _)) he))

theorem change_ok : change.Emits W (system (pivot D X r) x) :=
  square_ok (size_ok D x X r) _ _ (update_ok D x X r) (rhs_ok D x X r)

theorem trans_ok : trans.Emits (system D x) (system Dᵀ x) :=
  square_ok (InputAxis.rows D x) _ _
    (fun i j => chain (swap_ok _ _ _) (SystemOffsets.matrix D x j i)) (SystemOffsets.rhs D x)

theorem multiply_ok : multiply.Emits Q (system (D * X) x) :=
  square_ok (AxisProduct.rows D x X x) _ _ (AxisProduct.product D x X x)
    (fun i => chain (carry _ (peeked _ _)) (SystemOffsets.rhs D x i))

end FlatnessBits.Forward.Elim
