/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerOrigin
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerRead

/-! One record for every call to compact descent. An empty result
still carries the cost of forming, writing and solving that system.
Records are witnesses in a proof about the actual streaming program. -/
namespace FlatnessBits.LayerLedger
open BranchTape BranchSearch LiftPath LayerFeed LayerSlices
variable {m n : ℕ}

structure Entry (n : ℕ) where
  level : ℤ
  answer : Answer n
  steps : ℕ

variable (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def child (j : ℤ) : SystemReader.Input := ⟨m,n,c.childA A,c.childb A b j⟩

def setup (g : ℕ) (j : ℤ) :=
  let s := child c A b j
  LayerOrigin.charge c j g + ChildArithmetic.cost c A b j +
    ((write s).2 + MarkerHeader.cost s)

def actual (e : Entry n) : Prop :=
  let M := c.childA A
  let r := c.childb A b e.level
  CompactDescent.run M r (system M r) = some (e.answer,e.steps) ∧
    LiftPath.Valid M r e.answer

def returned (es : List (Entry n)) : Queue (n+1) :=
  es.filterMap fun e ↦ push c.D (c.origin e.level) e.answer

def total (g : ℕ) (js : List ℤ) (es : List (Entry n)) :=
  cost (coefficientGcd c.d).natAbs js +
    ((allowed c js).map (setup c A b g)).sum + (es.map Entry.steps).sum

theorem translated (j : ℤ) (hd : coefficientGcd c.d ∣ j) {g : ℕ}
    (hg : RowGcd.run c.d = some ((coefficientGcd c.d).natAbs, g)) :
    descend c A b j =
      pay (setup c A b g j) (LayerFeed.image (push c.D (c.origin j))
        (CompactDescent.run (c.childA A) (c.childb A b j)
          (system (c.childA A) (c.childb A b j)))) := by
  have hu := ChildArithmetic.execution c A b j
  unfold ChildArithmetic.run at hu
  rw [descend, LayerOrigin.execution c j hd hg, feed, Option.bind_some]
  dsimp only
  rw [feed, hu, Option.bind_some]
  dsimp only
  rw [decoded]
  simp only [LayerFeed.image,pay,Option.map_map,Function.comp_def,setup,child,Nat.add_assoc]
  rfl

theorem performed (hc : c.Valid A b) (hp : IsCompact (rational_matrix_polyhedron A b))
    {g : ℕ} (hg : RowGcd.run c.d = some ((coefficientGcd c.d).natAbs, g))
    (js : List ℤ) :
    ∃ es : List (Entry n), es.map Entry.level = allowed c js ∧
      (∀ e ∈ es, actual c A b e) ∧
      LayerFeed.scan c A b (coefficientGcd c.d).natAbs js =
        some (returned c es,total c A b g js es) := by
  induction js with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons j js ih =>
    obtain ⟨es,he,ha,ht⟩ := ih
    let d := (coefficientGcd c.d).natAbs
    have hu : LayerGuard.test d j = some (decide (coefficientGcd c.d ∣ j),fee d j) := by
      have h := LayerGuard.tested d j
      change _ = some (decide ((d : ℤ) ∣ j),fee d j) at h
      rw [show (d : ℤ) = coefficientGcd c.d from OriginWords.sign _] at h
      exact h
    by_cases hd : coefficientGcd c.d ∣ j
    · obtain ⟨_,hf⟩ := CompactDescent.certified n
      obtain ⟨a,t,hx,hv,_⟩ := hf (c.childA A) (c.childb A b j)
        (reduced_compact A b c.T (c.origin j) hc.2.1 hp)
      let e : Entry n := ⟨j,a,t⟩
      have hj : allowed c (j::js) = j::allowed c js := by simp [allowed,hd]
      refine ⟨e::es,by rw [hj,List.map_cons,he],?_,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨hx,hv⟩
        exact ha _ hr
      · have hr : returned c (e::es) = LayerImages.prepend (push c.D (c.origin j) a)
            (returned c es) := by
          simp only [returned,List.filterMap_cons,e]
          cases push c.D (c.origin j) a <;> rfl
        rw [LayerFeed.scan,hu,feed,Option.bind_some]
        simp only [decide_eq_true_eq,if_pos hd,translated c A b j hd hg,hx,LayerFeed.image,
          pay,Option.map_some,feed,Option.bind_some,ht,hr,total,hj,cost,List.map_cons,
          List.sum_cons,Option.some.injEq,Prod.mk.injEq,true_and,e,d]
        omega
    · have hj : allowed c (j::js) = allowed c js := by simp [allowed,hd]
      refine ⟨es,he.trans hj.symm,ha,?_⟩
      rw [LayerFeed.scan,hu,feed,Option.bind_some]
      simp only [decide_eq_true_eq,if_neg hd,ht,pay,Option.map_some,total,hj,cost,List.map_cons,
        List.sum_cons,Nat.add_assoc,d]

end FlatnessBits.LayerLedger
