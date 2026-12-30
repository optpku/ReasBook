/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerSearch

/-! Track the sets represented by individual queue entries, including
layers that disappear after compact descent. -/
namespace FlatnessBits.LayerSlices
open BranchSearch BranchTape LayerImages LiftPath
open FrontierFinish (region)
open LayerFeed (descend)
variable {m n : ℕ}
variable (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def distinct (rs : Queue (n + 1)) := rs.Pairwise fun x y ↦ Disjoint x.image y.image

def allowed (js : List ℤ) := js.filter fun j ↦ decide (coefficientGcd c.d ∣ j)

def part (js : List ℤ) := ⋃ j ∈ allowed c js, LayerPartition.image c A b j

theorem disjoint (hc : c.Valid A b) {j : ℤ} {js : List ℤ}
    (hd : coefficientGcd c.d ∣ j) (hn : j ∉ js) :
    Disjoint (LayerPartition.image c A b j) (part c A b js) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  simp only [part, Set.mem_iUnion] at hy
  obtain ⟨k,hk,hxk⟩ := hy
  obtain ⟨hk,hd'⟩ := List.mem_filter.mp hk
  have he : j ≠ k := by rintro rfl; exact hn hk
  exact Set.disjoint_left.mp
    (LayerPartition.disjoint c A b hc hd (of_decide_eq_true hd') he) hx hxk

theorem separate (a : Answer (n + 1)) (rs : Queue (n + 1)) (hd : distinct rs)
    (ha : Disjoint (region (prepend a [])) (region rs)) : distinct (prepend a rs) := by
  cases a with
  | none => exact hd
  | some r =>
    change List.Pairwise _ (r :: rs)
    refine List.pairwise_cons.mpr ⟨?_,hd⟩
    intro v hv
    refine Set.disjoint_left.mpr (fun x hx hy ↦ (Set.disjoint_left.mp ha) (a := x) ?_ ?_)
    · exact Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨List.mem_cons_self,hx⟩⟩
    · exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,hy⟩⟩

theorem single (hc : c.Valid A b) (hp : IsCompact (rational_matrix_polyhedron A b))
    (j : ℤ) (hj : coefficientGcd c.d ∣ j) :
    ∃ a t, descend c A b j = some (a,t) ∧
      (∀ rs, ready rs → ready (prepend a rs)) ∧
      ∀ rs, region (prepend a rs) = LayerPartition.image c A b j ∪ region rs := by
  obtain ⟨_,hg⟩ := RowGcd.certified
  obtain ⟨_,he,_⟩ := hg c.d
  obtain ⟨_,hw,_⟩ := ChildBits.certified c A b j
  have hy := LayerOutput.execution c A b j (OriginWords.execution c j hj he) hw
  obtain ⟨_,hf⟩ := CompactChild.certified n
  obtain ⟨a,u,hu,ha,_⟩ := hf (c.childA A) (c.childb A b j)
    (reduced_compact A b c.T (c.origin j) hc.2.1 hp)
  have h := LayerFeed.single c A b j
  rw [hy,LayerFeed.feed,Option.bind_some] at h
  simp only [LayerFeed.restoreChild,hu,LayerFeed.image,LayerFeed.pay,Option.map_some] at h
  rcases h with ⟨hf,_⟩ | ⟨z,_,v,hz,hv,_⟩
  · contradiction
  have heq := (Prod.mk.inj (Option.some.inj hz)).1
  subst z
  exact ⟨_,v,hv,fun _ hr ↦ prepend_ready c.D (c.origin j) ha hr,
    fun rs ↦ prepend_region c.D (c.origin j) rs ha⟩

theorem nodup : c.levels.Nodup := by
  exact List.Nodup.map (fun i k h ↦ by omega) List.nodup_range

end FlatnessBits.LayerSlices
