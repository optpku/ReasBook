/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelDispatch

namespace FlatnessBits.LevelAssembly
open Binary BitRoutine RowProduct GraphJoin BranchSearch LevelDispatch DescentShared
open FieldBranch (branch tag selected tagged)
open RecordBroadcast (each)
open PortBatch (pack Pair)

theorem traverse (a : ℤ → Bits) (p : ℤ → Pair) (xs : List ℤ) (f : BitRoutine)
    (h : ∀ i ∈ xs, f.Emits (a i) (pack [p i])) :
    (each f).Emits (items a xs) (pack (xs.map p)) := by
  have he := RecordBroadcast.traverse (fun i : {i // i ∈ xs} => a i.val)
    (fun i => pack [p i.val]) xs.attach (fun i => h i.val i.property)
  have e : pack (xs.map p) = xs.flatMap (fun i => pack [p i]) := by
    clear h he
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.flatMap_cons,← ih]
      cases p i <;> simp [pack,List.append_assoc]
  rw [e,items]
  have aux (g : ℤ → Bits) :
      xs.attach.flatMap (fun i => g i.val) = xs.flatMap g := by
    have eq : xs.attach.map Subtype.val = xs := by simp
    have hh := congrArg (List.flatMap g) eq
    rw [List.flatMap_map] at hh
    exact hh
  rw [← aux (frame ∘ a),← aux (fun i => pack [p i])]
  exact he

def routine (n : ℕ) (basis child : BitRoutine) :=
  (prepare n).seq (branch (tag false erase) (OperandBundle.fork
    (FieldOps.peek.seq basis) (FieldOps.drop.seq (each child))))

theorem projects (n : ℕ) (basis child : BitRoutine)
    (h : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
      IsCompact (rational_matrix_polyhedron A b) → ∀ d, DescentControl.Eligible A b d →
      ∀ j ∈ LevelEligible.levels A b d,
        basis.Emits (DirectionBits.input A b d) (ResidualPath.rows (makeCut d 0 0).D) ∧
        child.Emits (entry A b d j) (pack [pair (makeCut d 0 0) A b j])) :
    StageSelect.Projects n (routine n basis child) := by
  intro m A b hc d hd
  refine chain (prepared A b d hc hd) ?_
  unfold queue
  cases he : LevelEligible.levels A b d with
  | nil =>
    rw [no_jobs A b d he]
    exact selected _ _ false (tagged false (a := erase) ⟨1,rfl⟩)
  | cons j js =>
    have hh := h A b hc d hd
    rw [he] at hh
    have hb := (hh j List.mem_cons_self).1
    have ht := traverse (entry A b d) (pair (makeCut d 0 0) A b) (j::js) child
      (fun i hi => (hh i hi).2)
    unfold raw
    cases hl : Projection.extrema A b d with
    | none => simp [LevelEligible.levels,LevelProject.levels,hl] at he
    | some lr =>
      obtain ⟨l,r⟩ := lr
      rw [LevelEligible.same A b d hl] at he
      dsimp only
      rw [he,List.map_cons,share]
      exact selected _ _ true (OperandBundle.paired (chain (FieldOps.peeked _ _) hb)
        (chain (FieldOps.dropped _ _) ht))

end FlatnessBits.LevelAssembly
