/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentSingle

namespace FlatnessBits.DescentFixed
open BranchSearch Binary LiftPath DescentSplice DescentJobs DescentExit
variable {m n : ℕ} {f : BitRoutine}

theorem singleton {x y : Bits} (h : (one f).Emits x y) :
    (runner f).Emits (frame x) y := by
  have e := DescentJobs.traverse (f := one f) (fun _ : Unit => x) (fun _ => y)
    [()] (fun _ _ => h)
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply] using e

theorem missing (f : BitRoutine) : (runner f).Emits [] [] :=
  DescentJobs.traverse (f := one f) (fun _ : Unit => []) (fun _ => []) [] (fun _ h => by cases h)

theorem call (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (j : ℤ)
    {a : Answer n} {t : ℕ}
    (h : CompactDescent.run (c.childA A) (c.childb A b j)
      (system (c.childA A) (c.childb A b j)) = some (a,t)) :
    ∃ u v, EmitSystem.run ⟨m,n,c.childA A,c.childb A b j⟩ =
      some (system (c.childA A) (c.childb A b j),u) ∧
      ChildTape.call (m := m) CompactDescent.run (system (c.childA A) (c.childb A b j)) =
        some (a,v) := by
  obtain ⟨u,hu,_⟩ := EmitSystem.linear ⟨m,n,c.childA A,c.childb A b j⟩
  obtain ⟨v,hv,_⟩ := ChildTape.handoff _ _ CompactDescent.run h
  exact ⟨u,v+t,hu,hv⟩

/-- The fixed-row recursive call is run by the same list program as the
general layer scan. Its input depends only on the row and the system. -/
theorem fixed (hf : Implements n f)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (i : Fin m)
    (hc : IsCompact (rational_matrix_polyhedron A b)) (hi : scan A b = some i)
    {a : Answer (n+1)} {t : ℕ}
    (ht : FixedDescent.descend CompactDescent.run A b i (system A b) = some (a,t)) :
    (runner f).Emits (jobs A b (FixedProjection.direction A i)) (packet a) := by
  obtain ⟨_,hs⟩ := MeasuredSelection.selected n
  obtain ⟨l,u,hu,_,_,he⟩ := hs A b i hi
  rw [DescentSingle.jobs_eq _ _ _ _ he]
  rw [FixedDescent.descend,hu] at ht
  simp only [Option.bind_eq_bind,Option.bind_some] at ht
  cases hj : FixedLayer.level (FixedProjection.direction A i) l with
  | none =>
    rw [hj] at ht
    cases ht
    exact missing _
  | some j =>
    let d := FixedProjection.direction A i
    let c := makeCut d l l
    obtain ⟨_,hr⟩ := RowTransform.selected n
    obtain ⟨v,hv,_⟩ := hr A b i l j he hj
    obtain ⟨_,hg⟩ := CompactDescent.certified n
    obtain ⟨x,w,hw,_,_⟩ := hg (c.childA A) (c.childb A b j)
      (FixedLayer.child_compact A b d l j hc)
    obtain ⟨_,_,ho,hk⟩ := call c A b j hw
    have hm := ChildArithmetic.execution c A b j
    unfold ChildArithmetic.run at hm
    unfold c d at hm ho hk
    simp only [hj,hv,hm,ho,hk,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ht
    rw [← ht.1]
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,Function.comp_apply,List.append_nil]
    exact singleton (computed hf c A b j hw)

end FlatnessBits.DescentFixed
