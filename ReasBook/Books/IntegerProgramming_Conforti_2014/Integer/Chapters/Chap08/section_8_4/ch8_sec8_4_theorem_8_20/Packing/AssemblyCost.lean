/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Dimensions

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

variable {α β : Type} {S : ℕ}

@[simp] lemma ids_len (xs : List α) : (ids xs).out.length = xs.length := by
  rw [ids_eq,List.length_ofFn]

@[simp] lemma indexed_len (xs : Vec) : (indexed xs).out.length = xs.length := by simp [indexed]

lemma indexed_key {xs : Vec} {kw : Key × Word} (h : kw ∈ (indexed xs).out) :
    kw.1.length < xs.length := by
  simp only [indexed,bind_out,visit_spec,List.mem_map] at h
  obtain ⟨k,hk,rfl⟩ := h
  exact ids_mem hk

def indexCost (s : ℕ) := 2*s+1+(s*(2*s+6)+1)+1
def lineCost (s : ℕ) := s*(2*s+6)+3
def columnCost (s : ℕ) :=
  (4*s+1)+(2*s+1)+indexCost s+(s*(4*s+1+2*s+3)+1)+(2*s+1)+4

lemma index_cost (xs : Vec) (h : xs.length ≤ S) : (indexed xs).steps ≤ indexCost S := by
  let f (k : Key) : Work (Key × Word) := do return (k, ← fetch k xs)
  have hf (k : Key) (hk : k ∈ (ids xs).out) : (f k).steps ≤ 2*S+3 := by
    have := ids_mem hk
    have := fetch_steps k xs
    simp only [f,bind_steps,pure_steps]
    omega
  have g := visit_le _ _ _ hf
  rw [ids_len] at g
  simp only [indexed,bind_steps,ids_steps,indexCost]
  exact Nat.add_le_add_right (Nat.add_le_add (by omega) (g.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _))) _

lemma map_cost (f : α → β) (xs : List α) :
    (visit (fun i => pure (f i)) xs).steps = 1+4*xs.length := by
  simp [visit_steps,List.map_const',List.sum_replicate]; omega

lemma columns_cost (a : Source) (hp : a.patterns.length ≤ S)
    (hw : a.widths.length ≤ S) (he : a.slots.length ≤ S) :
    (columnsOf a).steps ≤ columnCost S := by
  let f (j : Key) := visit (fun i => pure (Sum.inr (j,i) : Column)) (indexed a.widths).out
  have h (j : Key) : (f j).steps = 1+4*a.widths.length ∧ (f j).out.length = a.widths.length := by
    unfold f
    rw [map_cost,indexed_len]
    simp
  have g := expand_steps f (ids a.slots).out _ _ h
  rw [ids_len] at g
  have hg : (expand f (ids a.slots).out).steps ≤ S*(4*S+1+2*S+3)+1 := by
    rw [g,Nat.add_comm 1 (4*a.widths.length),Nat.add_comm 1]
    gcongr
  have := index_cost _ hw
  unfold f at hg
  simp only [columnsOf,bind_steps,copy_steps,ids_steps,visit_spec,List.length_map,
    map_cost,columnCost]
  omega

lemma line_steps (cs : List Column) (hc : cs.length ≤ S) (f : Column → Work Signed)
    (b : Signed) (h : ∀ c, (f c).steps ≤ 2*S+3) : (line cs f b).steps ≤ lineCost S := by
  have g := visit_le f cs _ (fun c _ => h c)
  rw [Nat.add_assoc,show 3+3 = (6:ℕ) by rfl] at g
  have := Nat.mul_le_mul_right (2*S+6) hc
  simp only [line,bind_steps,pure_steps,lineCost]
  omega

lemma cap_steps (cs : List Column) (hc : cs.length ≤ S) (k : Key)
    (hk : k.length ≤ S) (b : Signed) : (line cs (capField k) b).steps ≤ lineCost S := by
  apply line_steps _ hc
  rintro (v|⟨r,i,w⟩)
  · simp [capField]
  · have := same_steps k r
    simp only [capField,bind_steps,pure_steps]; omega

lemma make_steps (cs : List Column) (hc : cs.length ≤ S) (k : Key)
    (hk : k.length ≤ S) (neg : Bool) (b : Signed) :
    (line cs (makeField k neg) b).steps ≤ lineCost S := by
  apply line_steps _ hc
  rintro (v|⟨r,i,w⟩)
  · have := fetch_steps k v
    simp only [makeField,bind_steps,pure_steps]; omega
  · have := same_steps k i
    simp only [makeField,bind_steps,pure_steps]; omega

lemma unit_cost (ks : List Key) (hk : ks.length ≤ S) (k : Key) (h : k.length ≤ S) :
    (unitLine ks k).steps ≤ lineCost S := by
  let f (j : Key) : Work Signed := do
    let b ← sameKey k j
    return if b then (true,[true]) else (false,[])
  have g (j : Key) : (f j).steps ≤ 2*S+3 := by
    have := same_steps k j
    simp only [f,bind_steps,pure_steps]; omega
  have u := visit_le f ks _ (fun j _ => g j)
  have := Nat.mul_le_mul_right (2*S+6) hk
  rw [Nat.add_assoc,show 3+3 = (6:ℕ) by rfl] at u
  unfold f at u
  simp only [unitLine,bind_steps,pure_steps,lineCost]
  omega

end CuttingStockProblem.Cells820.Packing
