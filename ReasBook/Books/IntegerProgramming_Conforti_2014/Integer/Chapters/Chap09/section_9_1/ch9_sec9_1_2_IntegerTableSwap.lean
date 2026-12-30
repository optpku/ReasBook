/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableAddresses

namespace FlatnessBits.IntegerTable
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open AxisVisit (table table_spec)
open AxisProduct (skip)
open VertexTuples (blocks)
open MatrixCommit (copyBits copy_spec)
open GraphJoin (concat together)
open DescentPacket (framed wrap)
open WordUnimodularInverse (cast)
open Forward.Elim (square square_ok convertShape convert_ok)
attribute [local irreducible] AxisVisit.table AxisPair.fetch AxisState.center
  FieldOffset.cell GaugeCheck.cast Forward.Elim.square Forward.Elim.convertShape
variable {n : ℕ}

open RowDigit (combine)
open SharpChoice (choose taken)
attribute [local irreducible] choose lift eqCode atCode write
  RowArithmetic.mul RowArithmetic.sub
variable {s : Bits} {src j k z : BitRoutine}
variable {V : ZMatrix n} {M : Shape n} {a : Fin n → ℚ} {u v : Fin n}

def rebuild (src f : BitRoutine) :=
  combine (write (src.seq width) f) (src.seq FieldOps.drop)

theorem rebuilt {f : BitRoutine} (hs : src.Emits s (state V M a)) (U : ZMatrix n)
    (hf : ∀ i l : Fin n, f.Emits (query l.val i.val s) (integer (U i l))) :
    (rebuild src f).Emits s (state U M a) :=
  concat (chain (write_ok (chain hs (width_ok V M a)) U hf) (framed _))
    (chain hs (dropped _ _))

def exchanged (j k : BitRoutine) := choose (eqCode here (lift j)) (lift k)
  (choose (eqCode here (lift k)) (lift j) here)

def swapColumns (src j k : BitRoutine) :=
  rebuild src (atCode (lift src) secondIndex (exchanged j k))

theorem exchanged_ok (hj : j.Emits s (natural u.val)) (hk : k.Emits s (natural v.val))
    (i l : Fin n) :
    (exchanged j k).Emits (query l.val i.val s) (natural (Equiv.swap u v l).val) := by
  have h₁ := lifted i l hj
  have h₂ := lifted i l hk
  have h₃ := first_ok i l s
  have h := taken (equal (i := l) (j := u) h₃ h₁) h₂
    (taken (equal (i := l) (j := v) h₃ h₂) h₁ h₃)
  rw [Equiv.swap_apply_def]
  by_cases h₄ : l = u
  · simpa only [exchanged,h₄,decide_true,if_true] using h
  · by_cases h₅ : l = v
    · subst l
      simpa [exchanged,h₄] using h
    · simpa [exchanged,h₄,h₅] using h

theorem swap_ok (hs : src.Emits s (state V M a)) (hj : j.Emits s (natural u.val))
    (hk : k.Emits s (natural v.val)) :
    (swapColumns src j k).Emits s (state (V * Matrix.swap ℤ u v) M a) := by
  apply rebuilt hs
  intro i l
  rw [Matrix.mul_swap_apply_equiv]
  exact read_at (i := i) (j := Equiv.swap u v l) (lifted i l hs) (second_ok i l s)
    (exchanged_ok (u := u) (v := v) hj hk i l)

end FlatnessBits.IntegerTable
