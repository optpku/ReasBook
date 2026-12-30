/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerSeek

namespace FlatnessBits.LayerReread
open BranchTape LiftPath LayerSource LayerCheckpoint LayerSeek
open ResidualStorage (encode factor)
variable {k : ℕ}

theorem raw (rs : Queue k) (i : Fin rs.length) :
    ∃ tail, (seek k i.val (encode rs) ⟨rs, rfl, i.isLt⟩).1.raw =
      ResidualPath.encode (rs.get i).path ++ tail := by
  rw [selected]
  exact ⟨_, rfl⟩

def one (rs : Queue k) (q : Source rs) :=
  let a := seek k q.1.val (encode rs) ⟨rs, rfl, q.1.isLt⟩
  let r := rs.get q.1
  let b := PackedPoint.solve r ⟨a.1.raw, raw rs q.1⟩ (vector q.2) (PackedPoint.legal r q.2)
  (b.1, a.2 + b.2)

theorem exact_one (rs : Queue k) (q : Source rs) :
    one rs q = ((load rs q).1, charge rs q.1.val + (load rs q).2) := by
  let r := rs.get q.1
  let x := seek k q.1.val (encode rs) ⟨rs, rfl, q.1.isLt⟩
  have hx : x.2 = charge rs q.1.val := congrArg Prod.snd (selected rs q.1 _)
  have he : PackedPoint.solve r ⟨x.1.raw, raw rs q.1⟩ (vector q.2) (PackedPoint.legal r q.2) =
      load rs q := PackedPoint.independence r _ _ _ _
  unfold one
  dsimp only
  rw [he, hx]

def run : (qs : List (Queue k)) → Input qs → List Bits × ℕ
  | [], _ => ([], 0)
  | rs :: tail, x =>
    let a := one rs x.1
    let b := run tail x.2
    (a.1 :: b.1, a.2 + b.2)

def reads : (qs : List (Queue k)) → Input qs → ℕ
  | [], _ => 0
  | rs :: tail, x => charge rs x.1.1.val + reads tail x.2

theorem exact_run (qs : List (Queue k)) (x : Input qs) :
    run qs x = ((LayerCheckpoint.run qs x).1, reads qs x + (LayerCheckpoint.run qs x).2) ∧
      reads qs x ≤ 15 * factor k * (qs.map storage).sum := by
  induction qs with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons rs qs ih =>
    obtain ⟨q, y⟩ := x
    obtain ⟨he, hb⟩ := ih y
    simp only [run, LayerCheckpoint.run, reads, exact_one, he, List.map_cons, List.sum_cons]
    constructor
    · exact Prod.ext rfl (by dsimp; omega)
    · have hs := (bound rs q.1.val).trans (Nat.mul_le_mul_left 15 (ResidualStorage.length rs))
      rw [← Nat.mul_assoc] at hs
      rw [Nat.mul_add]
      exact Nat.add_le_add hs hb

end FlatnessBits.LayerReread
