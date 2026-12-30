/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerEquation

/-! A log contains only completed queue-to-queue transfers. The final
positive answer or empty queue is charged separately. -/
namespace FlatnessBits.LayerTrail
open BranchTape LiftPath LayerMove LayerForest
open FrontierFinish (region amount)
open ResidualStorage (encode)
variable {k : ℕ}

structure Entry (k : ℕ) where
  queue : Queue k
  read : ℕ
  visit : ℕ

def Entry.volume (a : Entry k) := (encode a.queue).length

def bill (xs : List (Entry k)) :=
  11 * xs.length + (xs.map Entry.read).sum + (xs.map Entry.visit).sum +
    2 * (xs.map Entry.volume).sum

theorem bill_cons (a : Entry k) (xs : List (Entry k)) :
    bill (a :: xs) = 11 + a.read + a.visit + 2 * a.volume + bill xs := by
  simp only [bill, List.length_cons, List.map_cons, List.sum_cons]
  omega

inductive Trail : Queue k → List (Entry k) → Queue k → Prop
  | nil (rs) : Trail rs [] rs
  | cons {r : Residual k} {rs zs us : Queue k} {xs : List (Entry k)} {ys : Bits} {u : ℕ}
      (hl : live (r :: rs)) (hv : serve r rs hl = some (.inr ys, u))
      (he : ys ++ encode rs = encode zs) (later : Trail zs xs us) :
      Trail (r :: rs) (⟨zs, FrameCursor.cost r, u⟩ :: xs) us

def Stable (rs zs : Queue k) := live zs ∧ Separate zs ∧ region zs = region rs

theorem stable {rs zs : Queue k} {xs : List (Entry k)}
    (h : Trail rs xs zs) (hl : live rs) (hs : Separate rs) :
    Stable rs zs ∧ ∀ a ∈ xs, Stable rs a.queue := by
  induction h with
  | nil => exact ⟨⟨hl, hs, rfl⟩, by simp⟩
  | cons hl' hv he _ ih =>
    obtain ⟨vs, hv', hm, ha, hb⟩ := continue_queue _ _ hl' hs hv
    have eq := ResidualStorage.injective k (hv'.symm.trans he)
    subst vs
    obtain ⟨⟨hx, hy, hz⟩, hall⟩ := ih hm ha
    refine ⟨⟨hx, hy, hz.trans hb⟩, ?_⟩
    intro a hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨hm, ha, hb⟩
    obtain ⟨hx', hy', hz'⟩ := hall a hmem
    exact ⟨hx', hy', hz'.trans hb⟩

theorem cut {rs zs : Queue k} {xs ys : List (Entry k)}
    (h : Trail rs (xs ++ ys) zs) :
    ∃ us, Trail rs xs us ∧ Trail us ys zs := by
  induction xs generalizing rs with
  | nil => exact ⟨rs, .nil _, h⟩
  | cons a xs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hl hv he later =>
      obtain ⟨us, hp, hq⟩ := ih later
      exact ⟨us, .cons hl hv he hp, hq⟩

theorem lower (rs : Queue k) : storage rs ≤ (encode rs).length := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have h := (size_bounds r.s.A r.s.b).1
    rw [BranchTape.cons, show encode (r::rs) = ResidualStorage.record r ++ encode rs from rfl,
      ResidualStorage.record, List.length_append, List.length_append, List.length_append,
      ResidualPath.length, ResidualFrame.length, SystemReader.Input.encode, Residual.costSize]
    omega

theorem aggregate (xs : List (Entry k)) :
    11 * xs.length + 2 * (xs.map fun a ↦ storage a.queue).sum ≤ bill xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have h : storage a.queue ≤ a.volume := lower _
    rw [bill_cons, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem prefix_bound {rs zs : Queue k} {xs : List (Entry k)} (h : Trail rs xs zs) :
    storage zs ≤ storage rs + bill xs := by
  induction h with
  | nil => exact Nat.le_add_right _ _
  | @cons r rs zs us xs ys u _ _ _ ih =>
    rw [bill_cons]
    have h : storage zs ≤ (Entry.mk zs (FrameCursor.cost r) u).volume := lower _
    omega

end FlatnessBits.LayerTrail
