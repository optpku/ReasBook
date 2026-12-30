/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxPacket.Dense

namespace CuttingStockProblem.Cells820.BoxPacket
open BitRun FlatnessBits Packing Windows

def materialCost (m L : ℕ) :=
  2*(2*L+1) + 2*vectorCost m L + (1+4*(m+1)) + 6

def facetCost (n : ℕ) := lineCost n + (1+4*n) + 3

def shapeCost (n : ℕ) :=
  (2*n+1) + blockCost n + (2*n+1) + (n*(facetCost n+2*2+3)+1) +
    (2*lineCost n+3) + (2*(n*2)+1) + (2*n+1) + 9

lemma mark_steps (es : Ranges) (k : Packing.Key) :
    (mark k es).steps = 2*es.length+1 := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih => simp only [mark,bind_steps,pure_steps,ih,List.length_cons]; omega

lemma keys_length (n : ℕ) : (keys n).length = n := List.length_ofFn

lemma initial_steps (n : ℕ) : (visit (unitLine (keys n)) (keys n)).steps ≤ blockCost n := by
  apply block_steps _ (keys_length n).le
  intro k hk
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
  apply Packing.unit_cost _ (keys_length n).le
  rw [key_length]
  exact i.isLt.le

lemma facets_cost (n : ℕ) (u : IndexedRange) (hu : u.1.length ≤ n) :
    (facets (keys n) u).steps ≤ facetCost n ∧ (facets (keys n) u).out.length ≤ 2 := by
  have hn := Packing.unit_cost _ (keys_length n).le _ hu
  have hw : (unitLine (keys n) u.1).out.1.length = n := by
    simp [unitLine,keys_length]
  simp only [facets,bind_steps,bind_out,pure_steps,pure_out,map_cost,hw,facetCost,
    List.length_cons,List.length_nil]
  exact ⟨by omega,le_rfl⟩

lemma face_count (ks : List Packing.Key) (es : List IndexedRange) :
    (expand (facets ks) es).out.length = es.length*2 := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    rw [expand,bind_out,bind_out,copy_spec,List.length_append,ih]
    simp only [facets,bind_out,pure_out,List.length_cons,List.length_nil]
    omega

variable {m : ℕ} (p : CuttingStockProblem m) (a : Window p)

lemma material_steps :
    (material (BitRun.input p)).steps = materialCost m p.fieldBits := by
  have hv : ((ws p).map List.length).sum = m*p.fieldBits := by
    simp [ws,BitRun.vector,List.map_ofFn,Function.comp_def,CuttingStockProblem.Binary.word_length]
  have hl : (ws p).length = m := List.length_ofFn
  have ht : (visit trim (ws p)).steps = vectorCost m p.fieldBits := visits _ _
  have hw : (stock p).length = p.fieldBits := CuttingStockProblem.Binary.word_length _ _
  simp only [material,BitRun.input,bind_steps,pure_steps,parseWord_spec,parseVec_spec,trim_steps,
    map_cost,ht,hw,hv,hl,visit_spec,List.length_cons,List.length_map,materialCost,vectorCost]
  omega

lemma faces_steps :
    (expand (facets (keys (m+1))) (mark [] (endpoints p a)).out).steps ≤
      (m+1)*(facetCost (m+1)+2*2+3)+1 := by
  rw [endpoints,marks]
  refine (expand_le _ _ (facetCost (m+1)) 2 ?_).trans (by rw [List.length_ofFn])
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  apply facets_cost
  dsimp only
  rw [key_length]
  exact i.isLt.le

theorem assemble_steps : (assemble (BitRun.input p) (endpoints p a)).steps ≤
    materialCost m p.fieldBits + shapeCost (m+1) := by
  have hid : (ids (endpoints p a)).out = keys (m+1) := ids_spec List.length_ofFn
  have he : (endpoints p a).length = m+1 := List.length_ofFn
  have hm : (mark [] (endpoints p a)).out.length = m+1 := by
    rw [endpoints,marks,List.length_ofFn]
  have hu := initial_steps (m+1)
  have hf := faces_steps p a
  have hc : (columns p).length = m+1 := List.length_ofFn
  have hg := (pair_steps (columns p) hc.le ([],p.stockWidth.bits) (Nat.zero_le _)).1
  simp only [assemble,bind_steps,material_eq,material_steps,ids_steps,hid,he,mark_steps,
    copy_steps,face_count,hm,visit_spec,List.length_map,keys_length,pure_steps,shapeCost]
  omega

end CuttingStockProblem.Cells820.BoxPacket
