/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralRounding

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open Binary AxisProduct AxisCost Polynomial
attribute [local irreducible] BallObjective.oracle

def input (z : Space n ℚ) := packet A b (mat z) (vec z)
def plane (z : Space n ℚ) := BallCut.encode (BallObjective.answer A b (mat z) (vec z))

def peak : List (Space n ℚ) → ℕ
  | [] => 0
  | z :: zs => max (AxisInner.size A b (mat z) (vec z)) (peak zs)

/-- Replay one compiled call per rational query. Does not count construction
of the query list or arithmetic performed by the rational reference code. -/
def replay (zs : List (Space n ℚ)) :=
  zs.mapM fun z => IndexedCode.compute BallObjective.oracle (input A b z)

def Bill (z : Space n ℚ) (r : Bits × ℕ) :=
  r.1 = plane A b z ∧ Trace BallObjective.oracle (input A b z) r.1 r.2

theorem bill : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ) (xs : List (Space d ℚ)),
    ∃ rs, replay U v xs = some rs ∧ List.Forall₂ (Bill U v) xs rs ∧
      (xs.map (fun z => (input U v z).length)).sum + (rs.map Prod.snd).sum ≤
        xs.length * p.eval (peak U v xs) := by
  obtain ⟨p,hp⟩ := BallObjective.measured
  refine ⟨p,?_⟩
  intro r d U v xs
  induction xs with
  | nil => exact ⟨[],rfl,.nil,by simp⟩
  | cons z zs ih =>
    obtain ⟨rs,hr,hf,hb⟩ := ih
    obtain ⟨t,ht,hu⟩ := hp U v (mat z) (vec z)
    have he : IndexedCode.compute BallObjective.oracle (input U v z) =
        some (plane U v z,t) := ht.1
    refine ⟨(plane U v z,t) :: rs,?_,.cons ⟨rfl,ht⟩ hf,?_⟩
    · unfold replay at hr ⊢
      rw [List.mapM_cons,he]
      simp [hr]
    · simp only [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul]
      have h1 : (input U v z).length + t ≤ p.eval (peak U v (z :: zs)) :=
        hu.trans (evalMono p (le_max_left _ _))
      have h2 := hb.trans (Nat.mul_le_mul_left zs.length (evalMono p
        (show peak U v zs ≤ peak U v (z :: zs) from le_max_right _ _)))
      omega

end FlatnessBits.Central
