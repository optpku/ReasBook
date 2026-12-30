/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.AssemblyCost

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

variable {S D : ℕ}

def blockCost (s : ℕ) := s*(lineCost s+3)+1
def bodyCost (s d : ℕ) :=
  (2*s+1)+blockCost s+indexCost s+(s*(2*lineCost s+3+2*2+3)+1)+
  (s*(2*d+4)+1)+lineCost s+(2*(s*2)+1)+(2*s+1)+7

def buildCost (s d : ℕ) :=
  columnCost s+(2*s+1)+blockCost s+bodyCost s d+(2*s+1)+6

lemma block_steps {α : Type} (xs : List α) (hx : xs.length ≤ S)
    (f : α → Work Line) (hf : ∀ k ∈ xs, (f k).steps ≤ lineCost S) :
    (visit f xs).steps ≤ blockCost S :=
  (visit_le _ _ _ hf).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hx) _)

lemma pair_steps (cs : List Column) (hc : cs.length ≤ S)
    (u : Key × Word) (hu : u.1.length ≤ S) :
    (pair cs u).steps ≤ 2*lineCost S+3 ∧ (pair cs u).out.length = 2 := by
  have h := make_steps cs hc _ hu false (false,u.2)
  have k := make_steps cs hc _ hu true (sign true u.2)
  simp only [pair,bind_steps,pure_steps,bind_out,pure_out,List.length_cons,List.length_nil]
  exact ⟨by omega,trivial⟩

lemma pair_length (cs : List Column) (xs : List (Key × Word)) :
    (expand (pair cs) xs).out.length = xs.length*2 := by
  induction xs with
  | nil => simp [expand]
  | cons a xs ih =>
    rw [expand,bind_out,bind_out,copy_spec,List.length_append,ih]
    simp only [pair,bind_out,pure_out,List.length_cons,List.length_nil]
    omega

lemma body_cost (a : Source) (cs : List Column) (hc : cs.length ≤ S)
    (he : a.slots.length ≤ S) (hd : a.demand.length ≤ S)
    (hb : (residual a.budget a.slots).steps ≤ S*(2*D+4)+1) :
    (body a cs).steps ≤ bodyCost S D := by
  have h := block_steps (ids a.slots).out (by rwa [ids_len] : (ids a.slots).out.length ≤ S)
    (fun k => line cs (capField k) (false,a.stock))
    (fun k hk => cap_steps cs hc k ((ids_mem hk).le.trans he) _)
  have hg := expand_le (pair cs) (indexed a.demand).out (2*lineCost S+3) 2 (by
    intro u hu
    have h := pair_steps cs hc u ((indexed_key hu).le.trans hd)
    exact ⟨h.1,h.2.le⟩)
  rw [indexed_len] at hg
  have ht := hg.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)
  have hi := index_cost _ hd
  have hl := line_steps cs hc price (residual a.budget a.slots).out (by
    rintro (v|v) <;> simp [price])
  simp only [body,bind_steps,ids_steps,copy_steps,pair_length,indexed_len,visit_spec,
    List.length_map,ids_len,bodyCost]
  omega

variable {m : ℕ} (p : CuttingStockProblem m) {q : Job p} {B : ℕ}

theorem build_steps (h : Fits p q) (hb : B ≤ goal p) :
    (build (source p q B)).steps ≤ buildCost (side m) (digits p) := by
  let a := source p q B
  let cs := (columnsOf a).out
  have hd : a.demand.length ≤ side m := by simpa [a,source,vec] using items m
  have hw : a.widths.length ≤ side m := by simpa [a,source,vec] using items m
  have hp : a.patterns.length ≤ side m := by simpa [a,source] using h.plan p
  have he : a.slots.length ≤ side m := by rw [show a.slots = key q.2 from rfl,key_length]; exact h.slots p
  have hc : cs.length ≤ side m := by rw [show cs = order p q from columns_ok p q B,order_length]; exact h.cols p
  have hr := (residual_steps B q.2 (digits p) (hb.trans_lt (power p).2.2) (h.small p)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (h.slots p)) _)
  have ha := columns_cost a hp hw he
  have hb' := body_cost a cs hc he hd (D:=digits p) hr
  have hk : (ids cs).out.length ≤ side m := by rwa [ids_len]
  have hu := block_steps _ hk (unitLine (ids cs).out)
    (fun k hm => unit_cost _ hk k ((ids_mem hm).le.trans hc))
  change (build a).steps ≤ _
  unfold cs at hc hb' hu
  simp only [build,bind_steps,pure_steps,ids_steps,copy_steps,visit_spec,List.length_map,
    ids_len,buildCost]
  omega

end CuttingStockProblem.Cells820.Packing
