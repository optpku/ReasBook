/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerImages
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CompactChild

/-! Run compact descent on the word in each retained record. Preserve
the entire integer point set while reducing all remaining dimensions. -/
namespace FlatnessBits.LayerFrontier
open LiftPath BranchSearch Polynomial LayerImages
open LayerBatch (Record mass)
open FrontierFinish (amount region)
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (c : Cut n)

def visit (c : Cut n) : List (Record n) → Option (List (Residual (n + 1)) × ℕ)
  | [] => some ([], 0)
  | y :: ys => do
      let (a, t) ← CompactChild.run n y.2.2
      let (rs, u) ← visit c ys
      return (prepend (push c.D y.2.1 a) rs, t + u)

def children (ys : List (Record n)) :=
  ⋃ y ∈ ys, restore c.D y.2.1 '' points (c.childA A) (c.childb A b y.1)

theorem visited (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (c : Cut n)
    (s : ℕ) (ys : List (Record n)),
    RestoreSize.matrixSize c.D ≤ s → mass ys ≤ s →
    (∀ y ∈ ys, y.2.2 = system (c.childA A) (c.childb A b y.1) ∧
      IsCompact (rational_matrix_polyhedron (c.childA A) (c.childb A b y.1))) →
    ∃ rs t, visit c ys = some (rs, t) ∧ ready rs ∧
      region rs = children A b c ys ∧ t + amount rs + rs.length ≤ ys.length * p.eval s := by
  obtain ⟨p, hp⟩ := CompactChild.certified n
  refine ⟨X + X + p + 1, ?_⟩
  intro m A b c s ys hd hs hv
  induction ys with
  | nil =>
    refine ⟨[], 0, rfl, by simp [ready], by simp [region, children], by simp [amount]⟩
  | cons y ys ih =>
    rw [mass] at hs
    change EncodingSize.integer y.1 + EncodingSize.integerVector y.2.1 + y.2.2.length + mass ys ≤ s at hs
    obtain ⟨rs, u, hu, hr, he, bu⟩ :=
      ih (by omega) (fun z hz ↦ hv z (List.mem_cons_of_mem _ hz))
    obtain ⟨hw, hc⟩ := hv y List.mem_cons_self
    obtain ⟨a, t, ht, ha, bt⟩ := hp (c.childA A) (c.childb A b y.1) hc
    rw [← hw] at ht bt
    refine ⟨_, t + u, ?_, prepend_ready c.D y.2.1 ha hr, ?_, ?_⟩
    · simp only [visit, ht, hu, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · rw [prepend_region _ _ _ ha, he]
      simp only [children, List.mem_cons, Set.iUnion_iUnion_eq_or_left]
    · have hx := push_size c.D y.2.1 a
      have hy := bt.trans (evalMono p (show y.2.2.length ≤ s by omega))
      rw [prepend_amount, List.length_cons, Nat.succ_mul]
      have hl : (prepend (push c.D y.2.1 a) rs).length ≤ rs.length + 1 := by
        cases a <;> simp [push, prepend]
      simp only [eval_add, eval_X, eval_one] at bu ⊢
      omega

def run : ProjectedLayers.Result n → Option (List (Residual (n + 1)) × ℕ)
  | none => some ([], 0)
  | some (cut, ys) => visit cut ys

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (r : ProjectedLayers.Result n), ProjectedLayers.Sound A b r →
    ∃ rs t, run r = some (rs, t) ∧ ready rs ∧
      region rs = points A b ∧ t + amount rs + rs.length ≤ p.eval (ProjectedLayers.payload r) := by
  obtain ⟨p, hp⟩ := visited n
  refine ⟨X * p, ?_⟩
  intro m A b r h
  match r with
  | none =>
    change rational_matrix_polyhedron A b = ∅ at h
    refine ⟨[], 0, rfl, by simp [ready], ?_, Nat.zero_le _⟩
    ext z
    simp [region, points, h]
  | some (k, ys) =>
    obtain ⟨_, hy, hv, he⟩ := h
    let s := RestoreSize.matrixSize k.T + mass ys
    have hs : mass ys ≤ s := Nat.le_add_left _ _
    have hd : RestoreSize.matrixSize k.D ≤ s := (tail_size k).trans (Nat.le_add_right _ _)
    obtain ⟨rs, t, ht, hr, heq, hb⟩ := hp A b k s ys hd hs (by
      intro y hmem
      refine ⟨?_, (hv y hmem).2.2⟩
      rw [hy] at hmem
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
      rfl)
    refine ⟨rs, t, ht, hr, heq.trans he, ?_⟩
    rw [eval_mul, eval_X]
    exact hb.trans (Nat.mul_le_mul_right _ ((count ys).trans hs))

end FlatnessBits.LayerFrontier
