/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_30.Diagram

/-! Finite verification for the printed instance. Each filtering pass
removes a candidate only if a crossing line has no matching candidate. -/
namespace Crucipixel.Page95
open Search
abbrev Word := List ℤ
abbrev Domains := Fin 10 → List Word

def words : ℕ → List Word
  | 0 => [[]]
  | k+1 => (words k).map (0 :: ·) ++ (words k).map (1 :: ·)

lemma contains {v : Word} (h : ∀ a ∈ v, a = 0 ∨ a = 1) : v ∈ words v.length := by
  induction v with
  | nil => simp [words]
  | cons a v ih =>
    have hv := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rcases h a List.mem_cons_self with rfl | rfl
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩)

def initial (r : Fin 10 → List ℕ) : Domains :=
  fun i => (words 10).filter fun w => runs 0 w == r i

def admits (d : Domains) (x : Square) :=
  ∀ i, List.ofFn (fun j => x (i,j)) ∈ d i

def flip (x : Square) : Square := fun ij => x (ij.2,ij.1)

theorem init {x : Square} {r : Fin 10 → List ℕ}
    (hb : ExclusionIP.Binary x) (h : ∀ i, line (fun j => x (i,j)) = r i) :
    admits (initial r) x := by
  intro i
  refine List.mem_filter.mpr ⟨?_,beq_iff_eq.mpr (h i)⟩
  have hw := contains (v := List.ofFn (fun j => x (i,j))) (by
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact hb (i,j))
  simpa using hw

def narrow (d e : Domains) : Domains := fun i =>
  (d i).filter fun w => (List.finRange 10).all fun j =>
    (e j).any fun v => w[j.val]? == v[i.val]?

theorem keep {d e : Domains} {x : Square}
    (hd : admits d x) (he : admits e (flip x)) : admits (narrow d e) x := by
  intro i
  refine List.mem_filter.mpr ⟨hd i,List.all_eq_true.mpr fun j _ => ?_⟩
  exact List.any_eq_true.mpr ⟨_,he j,by simp only [List.getElem?_ofFn, j.isLt, i.isLt, dif_pos, flip, beq_self_eq_true]⟩

def r1 := narrow (initial R) (initial C)
def c1 := narrow (initial C) r1
def r2 := narrow r1 c1
def c2 := narrow c1 r2
def r3 := narrow r2 c2

theorem necessary {x} (h : solution R C x) : admits r3 x := by
  have hr : admits (initial R) x := init h.1 h.2.1
  have hc : admits (initial C) (flip x) := init (fun p => h.1 (p.2,p.1)) h.2.2
  have a : admits r1 x := keep hr hc
  have b : admits c1 (flip x) := keep hc a
  have c : admits r2 x := keep a b
  have d : admits c2 (flip x) := keep b c
  exact keep c d

end Crucipixel.Page95
