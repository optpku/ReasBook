/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathRoute

/-! Find the first zero-dimensional residual and lift it by (9.9) in
one program. A miss says only that the queue has no such residual. -/
namespace FlatnessBits.PathLeaf
open LiftPath BranchTape ResidualStorage RawRecord Polynomial
variable {k : ℕ}

def reader (k : ℕ) : BitRoutine :=
  ⟨linked k,fun l ↦ 16*l+3,16*X+3,fun l ↦ by simp⟩

theorem read (rs : Queue k) : (reader k).Emits (encode rs) (pathWord rs) := by
  obtain ⟨t,ht,hb⟩ := extracted_path rs
  exact ⟨_,run_mono ht hb⟩

def finish (k : ℕ) :=
  FieldBranch.branch (FieldBranch.tag true GraphJoin.erase)
    (FieldBranch.tag false (PathMachine.routine 0 k))

theorem miss (k : ℕ) : (finish k).Emits [false] [true] :=
  FieldBranch.selected _ _ false (FieldBranch.tagged true (a:=GraphJoin.erase) ⟨1,rfl⟩)

theorem hit {n : ℕ} (p : LiftPath.Path n k) (h : n = 0) :
    (finish k).Emits (true :: ResidualPath.encode p) (PackedLeaf.tag (p.apply 0)) := by
  subst n
  have hr := PathMachine.emits p 0
  rw [DirectLeaf.empty_input] at hr
  exact FieldBranch.selected _ _ true (FieldBranch.tagged false hr)

def machine (k : ℕ) := (reader k).seq (finish k)

theorem agrees (rs : Queue k) (h : PackedLeaf.Valid k (encode rs)) :
    (machine k).Emits (encode rs) ((DirectLeaf.scan k (encode rs) h).1.getD [true]) := by
  rcases DirectLeaf.split_queue rs with hp | ⟨a,r,b,rfl,hp,hz⟩
  · obtain ⟨t,_,ht⟩ := DirectLeaf.missed rs hp
    obtain ⟨u,hu,_⟩ := extracted_path rs
    have e := (Prod.mk.inj (run_unique hu ht)).1
    have hd : DirectLeaf.read k _ h = _ := TotalRun.agrees _ ht
    rw [DirectLeaf.no_hit hd]
    have hs := read rs
    rw [e] at hs
    exact BitRoutine.chain hs (miss k)
  · obtain ⟨t,_,ht⟩ := DirectLeaf.paired a r hp hz
    obtain ⟨u,hu,_⟩ := extracted_path (a ++ r::b)
    have e := (Prod.mk.inj (run_unique hu (ht b).2)).1
    obtain ⟨v,_,_,hv⟩ := DirectLeaf.first a r hp hz
    rw [(hv b h).1]
    have hs := read (a ++ r::b)
    rw [e] at hs
    exact BitRoutine.chain hs (hit r.path hz)

theorem certified (k : ℕ) :
    ∃ q : Polynomial ℕ, ∀ rs : Queue k, ∃ z u t,
      FrontierFinish.run rs = some (z,u) ∧
      IndexedCode.compute (machine k) (encode rs) = some (TapeReplay.encode z,t) ∧
      (TapeReplay.encode z).length < t ∧ t ≤ q.eval (encode rs).length := by
  obtain ⟨q,hq⟩ := (machine k).polynomial
  refine ⟨q,fun rs ↦ ?_⟩
  obtain ⟨z,u,v,hr,hs,_⟩ := DirectLeaf.correspondence rs ⟨rs,rfl⟩
  have he := agrees rs ⟨rs,rfl⟩
  rw [hs] at he
  have out : (z.map PackedLeaf.tag).getD [true] = TapeReplay.encode z := by cases z <;> rfl
  change (machine k).Emits (encode rs) ((z.map PackedLeaf.tag).getD [true]) at he
  rw [out] at he
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured he
  exact ⟨z,u,t,hr,ht,hl,by rw [hq];exact hb⟩

theorem feasible (k : ℕ) :
    ∃ q : Polynomial ℕ, ∀ rs : Queue k, (∀ r ∈ rs, r.ready) →
      ∃ z t, IndexedCode.compute (machine k) (encode rs) = some (TapeReplay.encode z,t) ∧
        (match z with
         | none => ∀ r ∈ rs, 0 < r.s.n
         | some x => x ∈ FrontierFinish.region rs) ∧
        (TapeReplay.encode z).length < t ∧ t ≤ q.eval (encode rs).length := by
  obtain ⟨q,hq⟩ := certified k
  obtain ⟨_,hf⟩ := FrontierFinish.certified k
  refine ⟨q,fun rs h ↦ ?_⟩
  obtain ⟨z,u,t,hu,ht,hl,hb⟩ := hq rs
  obtain ⟨y,v,hv,hy,_⟩ := hf rs h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hu.symm.trans hv))
  exact ⟨_,_,ht,hy,hl,hb⟩

end FlatnessBits.PathLeaf
