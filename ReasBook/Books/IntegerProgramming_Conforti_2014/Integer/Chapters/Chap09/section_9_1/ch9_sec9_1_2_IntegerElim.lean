/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerRows

namespace FlatnessBits.IntegerElim
open Binary IntegerRows ScaledInequality
variable {m n : ℕ} {s : Projection.System (n+1)} {v : Fin s.m → Row (n+1)}

def pivot (r : Row (n+1)) := r (Fin.last n).succ

def combine (r u : Row (n+1)) : Row n :=
  fun j => pivot r * u j.castSucc - pivot u * r j.castSucc

def lower (r : Row (n+1)) : Row n := fun j => r j.castSucc

def out (w : Fin m → Row (n+1)) : Projection.Index m → Row n
  | .inl (i,k) => combine (w i) (w k)
  | .inr i => lower (w i)

def reduced (s : Projection.System (n+1)) (v : Fin s.m → Row (n+1)) :
    Fin (Projection.step s.A s.b).m → Row n :=
  fun j => out v ((Projection.rows s.A).get j)

theorem sign (h : Represents s v) (i : Fin s.m) :
    (0 < pivot (v i) ↔ 0 < s.A i (Fin.last n)) ∧
    (pivot (v i) < 0 ↔ s.A i (Fin.last n) < 0) ∧
    (pivot (v i) = 0 ↔ s.A i (Fin.last n) = 0) := by
  obtain ⟨a,ha,e⟩ := h i
  have he : (pivot (v i) : ℚ) = a * s.A i (Fin.last n) := e _
  rw [← Int.cast_pos (R := ℚ),← Int.cast_lt_zero (R := ℚ),← Int.cast_eq_zero (α := ℚ),he]
  simp [mul_pos_iff_of_pos_left ha,mul_neg_iff,ha,not_lt_of_ge ha.le,ha.ne']

theorem line_step (s : Projection.System (n+1)) (k : Fin (Projection.step s.A s.b).m)
    (j : Fin (n+1)) :
    line (Projection.step s.A s.b).A (Projection.step s.A s.b).b k j =
      Projection.combine s.A (fun i => line s.A s.b i j.castSucc) ((Projection.rows s.A).get k) := by
  cases j using Fin.cases <;> rfl

theorem represents (h : Represents s v) :
    Represents (Projection.step s.A s.b) (reduced s v) := by
  intro k
  unfold reduced
  cases e : (Projection.rows s.A).get k with
  | inr i =>
    obtain ⟨a,ha,ea⟩ := h i
    refine ⟨a,ha,fun j => ?_⟩
    rw [line_step,e]
    exact ea j.castSucc
  | inl ik =>
    obtain ⟨i,l⟩ := ik
    obtain ⟨a,ha,ea⟩ := h i
    obtain ⟨b,hb,eb⟩ := h l
    refine ⟨a*b,mul_pos ha hb,fun j => ?_⟩
    rw [line_step,e,out,combine,Projection.combine,Int.cast_sub,Int.cast_mul,Int.cast_mul,
      pivot,pivot,ea,eb,eb,ea]
    simp only [line,Fin.cons_succ]
    ring

theorem ordered (s : Projection.System (n+1)) (v : Fin s.m → Row (n+1)) :
    table (reduced s v) =
      (Projection.rows s.A).flatMap (fun i => frame (fields (out v i))) := by
  let xs := Projection.rows s.A
  have e : (List.finRange xs.length).map xs.get = xs := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  exact (show (List.finRange xs.length).flatMap
      (fun i => frame (fields (out v (xs.get i)))) =
      xs.flatMap (fun j => frame (fields (out v j))) from by
    conv => rhs; rw [← e,List.flatMap_map])

end FlatnessBits.IntegerElim
