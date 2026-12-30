/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12.Value

/-! Self-reduction on the optimal face. After each successful restriction
there is still a minimizing path; every retained processed arc is mandatory
for all minimizing paths consistent with the current restrictions. -/
namespace Path412
open LPCalls ChapterOneCheck
variable (d : Net)

def mark (u : Mask d) (a : Fin d.m) : Mask d :=
  Vector.ofFn fun j => if j = a then true else u.get j

lemma mark_iff (u : Mask d) (a : Fin d.m) (p : List (Fin d.m)) :
    avoids d (mark d u a) p ↔ avoids d u p ∧ a ∉ p := by
  simp only [avoids,mark,Vector.get_ofFn]
  constructor
  · intro h
    have e : a ∉ p := fun ha => by simpa using h a ha
    refine ⟨?_,e⟩
    intro j hj
    exact (if_neg (show j ≠ a by rintro rfl; contradiction)).symm.trans (h j hj)
  · rintro ⟨h,e⟩ j hj
    rw [if_neg (show j ≠ a by rintro rfl; contradiction)]
    exact h _ hj

/-- Per-field scan to form dense incidence, RHS, objective and bound
entries from the endpoint list and restriction vector. One more row for
the objective, one more column for the right hand side. -/
def assemble (u : Mask d) :=
  ((query d u).sys.m+1)*(d.m+1)*Equal324.move (bits d)

structure State (d : Net) where
  excluded : Mask d
  calls : ℕ
  solver : ℕ
  other : ℕ
  deriving Repr

def prune (solve : Solver) (v : ℚ) : List (Fin d.m) → State d
  | [] => ⟨blank d,0,0,d.m+1⟩
  | i::l =>
    let s := prune solve v l
    let u := mark d s.excluded i
    let z := solve (query d u)
    let test := threshold v z.1
    ⟨if test.1 then u else s.excluded, s.calls+1, s.solver+z.2,
      s.other + assemble d u + z.1.bits + test.2 + Equal324.move (bits d)⟩

structure Stable (v : ℚ) (l : List (Fin d.m)) (u : Mask d) : Prop where
  somePath : possible d u v
  must : ∀ p, (graph d).IsStPath p → avoids d u p → (graph d).pathLength p ≤ -(v:ℝ) →
    ∀ a ∈ l, u.get a = false → a ∈ p

lemma prune_spec (g : Given d) {solve : Solver} (h : Correct solve) (v : ℚ)
    (hv : possible d (blank d) v) (l : List (Fin d.m)) :
    Stable d v l (prune d solve v l).excluded := by
  induction l with
  | nil => exact ⟨hv,by simp⟩
  | cons i l ih =>
    let u := (prune d solve v l).excluded
    let b := mark d u i
    have eq : (threshold v (solve (query d b)).1).1 = true ↔ possible d b v :=
      (threshold_iff _ _ _ (h _)).trans (supported d g.distinct g.nonneg _ _).symm
    change Stable d v (i::l)
      (if (threshold v (solve (query d b)).1).1 then b else u)
    split
    next e =>
      refine ⟨eq.mp e,?_⟩
      intro p hp hu hl a ha hf
      have k := (mark_iff d u i p).mp hu
      have ne : a ≠ i := by intro he; simp [b,mark,he] at hf
      exact ih.must p hp k.1 hl a ((List.mem_cons.mp ha).resolve_left ne)
        (by simpa [b,mark,ne] using hf)
    next e =>
      refine ⟨ih.somePath,?_⟩
      intro p hp hu hl a ha hf
      rcases List.mem_cons.mp ha with rfl|ha
      · by_contra he
        exact e (eq.mpr ⟨p,hp,(mark_iff ..).mpr ⟨hu,he⟩,hl⟩)
      · exact ih.must p hp hu hl a ha hf

structure Output (d : Net) where
  arcs : Mask d
  calls : ℕ
  solver : ℕ
  other : ℕ
  deriving Repr

def run (solve : Solver) : Output d :=
  let z := solve (query d (blank d))
  let s := prune d solve (target z.1) (List.finRange d.m)
  ⟨Vector.ofFn (fun a => !(s.excluded.get a)),s.calls+1,s.solver+z.2,
    s.other + assemble d (blank d) + z.1.bits + Equal324.move (bits d)⟩

theorem correct (g : Given d) {solve : Solver} (h : Correct solve) :
    ∃ p, (graph d).IsShortestStPath p ∧ ∀ a, (run d solve).arcs.get a = true ↔ a ∈ p := by
  obtain ⟨hv,lo⟩ := initial d g (h _)
  have hs := prune_spec d g h _ hv (List.finRange d.m)
  obtain ⟨p,hp,hu,hl⟩ := hs.somePath
  refine ⟨p,⟨hp,fun q hq => hl.trans (lo q hq)⟩,?_⟩
  intro a
  simp only [run,Vector.get_ofFn,Bool.not_eq_true']
  exact ⟨hs.must p hp hu hl a (List.mem_finRange _),hu a⟩

theorem characteristic (g : Given d) {solve : Solver} (h : Correct solve) :
    (graph d).IsCharacteristicVectorOfShortestStPath
      (fun a => if (run d solve).arcs.get a then 1 else 0) := by
  obtain ⟨p,hp,e⟩ := correct d g h
  refine ⟨p,hp,?_⟩
  funext a
  simp [circuit_characteristic_vector_apply,e]

end Path412
