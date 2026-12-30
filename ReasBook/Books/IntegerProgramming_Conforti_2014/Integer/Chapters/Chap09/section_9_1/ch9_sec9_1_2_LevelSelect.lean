/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelFilter

namespace FlatnessBits.LevelSelect

open Binary Polynomial LevelFilter
open ProgramChain (step)

def tagged (f : ℤ → Bool) (js : List ℤ) := js.flatMap fun j => f j :: integer j
def plain (js : List ℤ) := js.flatMap integer

def cost (f : ℤ → Bool) (js : List ℤ) :=
  (tagged f js).length + (plain (js.filter f)).length + 2

theorem bound (f : ℤ → Bool) (js : List ℤ) :
    (plain (js.filter f)).length ≤ (tagged f js).length := by
  induction js with
  | nil => exact le_rfl
  | cons j js ih =>
    unfold plain tagged at *
    cases h : f j <;> simp only [List.filter_cons,h,↓reduceIte,Bool.false_eq_true,
      List.flatMap_cons,List.length_append,List.length_cons] <;> omega

theorem scan (f : ℤ → Bool) (js : List ℤ) (acc : Bits) :
    execute code (cost f js) ⟨0,tagged f js,[],acc⟩ =
      some (acc.reverse ++ plain (js.filter f),cost f js) := by
  induction js generalizing acc with
  | nil =>
    change _ = some (acc.reverse ++ [],2)
    rw [List.append_nil]
    rfl
  | cons j js ih =>
    have he : tagged f (j :: js) = f j :: (integer j ++ tagged f js) := rfl
    cases h : f j
    · have hs : (j :: js).filter f = js.filter f := by simp [h]
      have hc : cost f (j :: js) = cost f js + ((integer j).length + 1) := by
        simp only [cost,he,hs,List.length_append,List.length_cons]
        omega
      rw [hc,he,h,hs]
      exact omitted j _ acc (ih acc)
    · have hs : (j :: js).filter f = j :: js.filter f := by simp [h]
      have hp : plain (j :: js.filter f) = integer j ++ plain (js.filter f) := rfl
      have hc : cost f (j :: js) = cost f js + (2*(integer j).length + 1) := by
        simp only [cost,he,hs,hp,List.length_append,List.length_cons]
        omega
      rw [hc,he,h,hs,hp]
      have ht := ih ((integer j).reverse ++ acc)
      rw [List.reverse_append,List.reverse_reverse,List.append_assoc] at ht
      exact kept j _ acc ht

def select (xs : Bits) := IndexedCode.evalCode code xs (2*xs.length+2)

theorem execution (f : ℤ → Bool) (js : List ℤ) :
    select (tagged f js) = some (plain (js.filter f),cost f js) := by
  rw [select,IndexedCode.exact_run]
  exact run_mono (show run code (tagged f js) (cost f js) = _ from scan f js [])
    (by unfold cost; have := bound f js; omega)

end FlatnessBits.LevelSelect
