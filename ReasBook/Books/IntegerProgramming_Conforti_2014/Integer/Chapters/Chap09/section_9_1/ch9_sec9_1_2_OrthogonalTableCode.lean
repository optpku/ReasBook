/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OrthogonalRatioCode

namespace FlatnessBits.OrthogonalTableCode
open Binary BitRoutine VertexQuotient Conforti96.RationalOrthogonal OrthogonalRatioCode
attribute [local irreducible] ratioCode GaugeProduct.difference GaugeProduct.sum
variable {n : ℕ} {s : Bits}
abbrev Rows (n : ℕ) := Fin n → Codes n

def Reads (F : Rows n) (s : Bits) (T : Table n) := ∀ j, Emits (F j) s (T j)

def term (f : Codes n) (G : Rows n) (j k i : Fin n) :=
  if i < j then GaugeProduct.product (ratioCode f (G i)) (G i k) else literal 0

def subtract (f : Codes n) (G : Rows n) (j : Fin n) : Codes n :=
  fun k => GaugeProduct.difference (f k) (GaugeProduct.sum (term f G j k))

theorem subtracted {f : Codes n} {G : Rows n} {x : Vec n} {T : Table n}
    (hf : Emits f s x) (hg : Reads G s T) (j : Fin n) :
    Emits (subtract f G j) s (residual x T j) := by
  intro k
  have ht (i : Fin n) : (term f G j k i).Emits s
      (rational (if i < j then ratio x (T i) * T i k else 0)) := by
    unfold term
    split
    · exact GaugeProduct.times (evaluated hf (hg i)) (hg i k)
    · exact constantQ _ _
  have h := GaugeProduct.minus (hf k) (GaugeProduct.summed _ _ ht)
  have e : Finset.univ.filter (fun i => i < j) = Finset.Iio j := by ext; simp
  rw [← Finset.sum_filter,e] at h
  simpa only [Conforti96.RationalOrthogonal.residual, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

def build (F : Rows n) : ℕ → Rows n
  | 0 => fun _ _ => literal 0
  | m + 1 =>
    let G := build F m
    if h : m < n then
      let j : Fin n := ⟨m,h⟩
      Function.update G j (subtract (F j) G j)
    else G

theorem built {F : Rows n} {X : Table n} (hf : Reads F s X) (m : ℕ) :
    Reads (build F m) s (table X m) := by
  induction m with
  | zero => exact fun _ _ => constantQ 0 s
  | succ m ih =>
    rw [build,table]
    dsimp only
    split
    · rename_i h
      intro k
      by_cases e : k = (⟨m,h⟩ : Fin n)
      · subst k
        rw [Function.update_self,Function.update_self]
        exact subtracted (hf _) ih _
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact ih _
    · exact ih

end FlatnessBits.OrthogonalTableCode
