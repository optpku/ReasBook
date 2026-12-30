/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueReturn

/-! Return a point from a retained tape. Copy only the encoded path
before joining it to the terminal vector. The suffix can have any length. -/
namespace FlatnessBits.PointReturn
open LiftPath ReplayWords
variable {d k : ℕ}

def machine (d k : ℕ) := FieldBranch.tag false (PathMachine.routine d k)

def replay (d k : ℕ) (xs : Bits) (h : ReplayPack.Valid d k xs) :=
  (IndexedCode.compute (machine d k) xs).get (by
    obtain ⟨p,z,rfl⟩ := h
    obtain ⟨_,he,_⟩ := IndexedCode.measured (FieldBranch.tagged false (PathMachine.emits p z))
    rw [machine,he];rfl)

theorem paid {xs : Bits} (h : ReplayPack.Valid d k xs) :
    let a := replay d k xs h
    let b := ReplayPack.run d k xs h
    a.1 = false :: b.1 ∧ a.1.length < a.2 ∧ a.2 ≤ (machine d k).fuel xs.length := by
  obtain ⟨p,z,rfl⟩ := h
  obtain ⟨t,ht,_⟩ := ReplayPack.certified p z ⟨p,z,rfl⟩
  obtain ⟨u,hu,hl,hb⟩ := IndexedCode.measured (FieldBranch.tagged false (PathMachine.emits p z))
  change IndexedCode.compute (machine d k) _ = _ at hu
  simp only [replay,Option.get_of_eq_some _ hu,ht]
  exact ⟨True.intro,hl,hb⟩

def point (k : ℕ) (v : PathCursor.View) (bs : Bits)
    (h : PathSlice.Valid v.body.width k v.raw bs) :=
  let x := PathSlice.assemble v.body.width k v.raw bs (PathSlice.starts h)
  let y := replay v.body.width k x.1 (PathSlice.legal h)
  (y.1,x.2+y.2)

theorem prefix_cost {xs bs : Bits} (h : PathSlice.Valid d k xs bs) :
    let x := PathSlice.assemble d k xs bs (PathSlice.starts h)
    d ≤ k ∧ x.1.length < x.2 := by
  obtain ⟨p,tail,z,rfl,rfl⟩ := h
  simp only [PathSlice.assembled]
  exact ⟨p.dimension,by omega⟩

theorem execution (p : LiftPath.Path d k) (tail : Bits) (z : Fin d → ℤ) :
    ∃ t, run (machine d k).code (input p z) ((machine d k).fuel (input p z).length) =
        some (false :: vector (p.apply z),t) ∧
      ∀ h : PathSlice.Valid d k (ResidualPath.encode p ++ tail) (vector z),
        let x := PathSlice.assemble d k (ResidualPath.encode p ++ tail) (vector z) (PathSlice.starts h)
        (replay d k x.1 (PathSlice.legal h)).1 = false :: vector (p.apply z) ∧
        x.2 + (replay d k x.1 (PathSlice.legal h)).2 = 4*p.size+2*(input p z).length+4+t := by
  obtain ⟨t,ht⟩ := FieldBranch.tagged false (PathMachine.emits p z)
  refine ⟨_,ht,fun h ↦ ?_⟩
  suffices ∀ x : Bits × ℕ, x = (input p z,4*p.size+2*(input p z).length+4) →
      ∀ g, (replay d k x.1 g).1 = false :: vector (p.apply z) ∧
        x.2 + (replay d k x.1 g).2 = 4*p.size+2*(input p z).length+4+t from
    this _ (PathSlice.assembled p tail z _) (PathSlice.legal h)
  rintro _ rfl g
  have he : IndexedCode.compute (machine d k) (input p z) =
      some (false :: vector (p.apply z),t) := by
    rw [IndexedCode.compute,IndexedCode.exact_run];exact ht
  simp only [replay,Option.get_of_eq_some _ he,and_self]

end FlatnessBits.PointReturn
