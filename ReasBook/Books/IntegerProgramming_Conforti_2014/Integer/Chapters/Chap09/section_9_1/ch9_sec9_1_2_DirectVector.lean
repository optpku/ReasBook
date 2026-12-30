/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StreamedRow

namespace FlatnessBits.DirectVector
open Conforti96 RationalOrthogonal FieldReader
variable {n : ℕ}

theorem valid (xs : Bits) (h : Prefix n xs) (i : Fin n) :
    WordReduce.Valid ((StreamedRow.row n xs h).1 i) := by
  obtain ⟨v,r,rfl⟩ := h
  rw [StreamedRow.exact]
  obtain ⟨hv,_⟩ := represents (v i)
  exact hv

def unpack (n : ℕ) (xs : Bits) (h : Prefix n xs) : Vec n × Bits × ℕ :=
  let result := StreamedRow.row n xs h
  (fun i ↦ WordReduce.pack (result.1 i) (valid xs h i),result.2)

theorem unpack_spec (v : Vec n) (tail : Bits) (h : Prefix n (rationals v ++ tail)) :
    unpack n (rationals v ++ tail) h = (v,tail,rowCost v) := by
  have e := StreamedRow.exact v tail h
  apply Prod.ext
  · funext i
    obtain ⟨hv,he⟩ := represents (v i)
    exact (show ∀ f, f = data (v i) → ∀ hf, WordReduce.pack f hf = v i from by
      intro f hf
      subst f
      exact fun _ ↦ he) _ (congrFun (congrArg Prod.fst e) i) (valid _ h i)
  · change (StreamedRow.row n (rationals v ++ tail) h).2 = _
    rw [e]


theorem unpack_eq : unpack = FieldReader.unpack := by
  funext n xs h
  obtain ⟨v,t,rfl⟩ := h
  rw [unpack_spec,FieldReader.unpack_spec]

end FlatnessBits.DirectVector
