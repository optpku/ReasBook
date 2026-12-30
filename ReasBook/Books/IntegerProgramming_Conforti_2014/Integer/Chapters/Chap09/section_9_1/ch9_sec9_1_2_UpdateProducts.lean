/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateFields

namespace FlatnessBits.UpdateCode
open scoped Matrix
open Binary BitRoutine FieldOps FieldOffset AxisFold
open GraphJoin (concat together)
open AxisProduct (packet rowCount rowDim skip rows columns)
open VertexQuotient (literal constantQ divide divided)
open GaugeProduct (product times minus difference)
open TrialTransport (plus added)
open Central (State rate ceilingRoot)
open QueueCount (marks)
attribute [local irreducible] AxisFold.dot AxisFold.total GaugeProduct.product GaugeProduct.difference
  VertexQuotient.divide TrialTransport.plus SharpChoice.choose

attribute [local irreducible] totalDiv column AxisProduct.right AxisProduct.left

theorem indexed_dot {ι : Type} [Fintype ι] {k : ℕ} (e : Fin k ≃ ι) (x y : ι → ℚ)
    {c f g : BitRoutine} {s : Bits} (hc : c.Emits s (marks k))
    (hx : ∀ i : Fin k, f.Emits (natural i.val ++ s) (rational (x (e i))))
    (hy : ∀ i : Fin k, g.Emits (natural i.val ++ s) (rational (y (e i)))) :
    (dot c f g).Emits s (rational (x ⬝ᵥ y)) := by
  have he : (x ∘ e) ⬝ᵥ (y ∘ e) = x ⬝ᵥ y := e.sum_comp (fun i => x i * y i)
  rw [← he]
  exact evaluated hc _ _ hx hy

variable {ι : Type} [Fintype ι] {k : ℕ}
variable (e : Fin k ≃ ι) (S : State ι) (d : ι → ℚ)
local notation "T" => data e S d
local notation "U" => (d ᵥ* Prod.fst S)

def row := dot rowDim AxisProduct.right column
def square := dot rowCount row row
def image := dot rowDim AxisProduct.left (FieldOps.drop.tail.seq row)

theorem row_ok (j : Fin k) :
    row.Emits (natural j.val ++ T) (rational (U (e j))) :=
  indexed_dot e d (fun i => S.1 i (e j)) (inner e S d j)
    (fun i => AxisProduct.center (mat e S) (S.2 ∘ e) (mat e S) (d ∘ e) j i)
    (col_ok e S d j)

theorem square_ok : square.Emits T (rational (U ⬝ᵥ U)) :=
  indexed_dot e U U (number e S d) (row_ok e S d) (row_ok e S d)

theorem image_ok (i : Fin k) :
    image.Emits (natural i.val ++ T) (rational ((S.1 *ᵥ U) (e i))) :=
  indexed_dot e (S.1 (e i)) U (inner e S d i)
    (fun j => AxisProduct.coefficient (mat e S) (S.2 ∘ e) (mat e S) (d ∘ e) i j)
    (fun j => chain (carry _ (skip _ _)) (row_ok e S d j))

end FlatnessBits.UpdateCode
