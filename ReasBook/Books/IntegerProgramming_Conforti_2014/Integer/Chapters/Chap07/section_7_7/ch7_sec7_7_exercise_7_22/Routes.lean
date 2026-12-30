/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_8_1.ch4_sec4_8_1_theorem_4_34
namespace Mix722
variable {n : ℕ}

variable (b : Fin n → ℚ) (y : Fin (n+1) → ℚ)

def f (i : Fin n) := Int.fract (b i)
def z (i : Fin n) := y i.succ - (⌊b i⌋ : ℚ)
abbrev Step (i j : Fin n) := i < j ∧ f b i < f b j
abbrev Endpoints (i j : Fin n) := i = j ∨ Step b i j

def Chain (i j : Fin n) : List (Fin n) → Prop
  | [] => i = j
  | k :: ks => Step b i k ∧ Chain k j ks

def cost (i : Fin n) : List (Fin n) → ℚ
  | [] => 0
  | k :: ks => (f b k - f b i) * z b y k + cost k ks

theorem chain_bounds {i j : Fin n} {s : List (Fin n)} (h : Chain b i j s) :
    Endpoints b i j ∧ i.val + s.length ≤ j.val ∧ ∃ t, (i::s).reverse = j :: t := by
  induction s generalizing i with
  | nil =>
    change i = j at h
    subst j
    exact ⟨Or.inl rfl, le_rfl, [], rfl⟩
  | cons k s ih =>
    rw [Chain] at h
    obtain ⟨e,hl,t,ht⟩ := ih h.2
    refine ⟨Or.inr ?_, ?_, t ++ [i], by rw [List.reverse_cons, ht]; rfl⟩
    · rcases e with rfl|⟨hk,hf⟩
      · exact h.1
      exact ⟨h.1.1.trans hk, h.1.2.trans hf⟩
    · have := h.1.1
      simp only [List.length_cons]
      omega

def best {α : Type} (c : α → ℚ) (x : α) : List α → α
  | [] => x
  | a :: l =>
    let r := best c x l
    if c a ≤ c r then a else r

private theorem best_spec {α : Type} (c : α → ℚ) (x : α) (l : List α) :
    (best c x l = x ∨ best c x l ∈ l) ∧ c (best c x l) ≤ c x ∧
      ∀ a ∈ l, c (best c x l) ≤ c a := by
  induction l with
  | nil => simp [best]
  | cons a l ih =>
    rw [best]
    split
    next h =>
      refine ⟨Or.inr (by simp), h.trans ih.2.1, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact le_rfl
      exact h.trans (ih.2.2 t ht)
    next h =>
      refine ⟨ih.1.imp_right (List.mem_cons_of_mem _), ih.2.1, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact le_of_not_ge h
      exact ih.2.2 t ht

def direct (i j : Fin n) : List (Fin n) := if i = j then [] else [j]

/-- One relaxation compares at most n continuations to the direct edge.
The previous n by n layer is materialized once. Only successor coordinates enter costs. -/
def routes : ℕ → Fin n → Fin n → List (Fin n)
  | 0 => direct
  | d+1 =>
    let prev := routes d
    let table := Vector.ofFn fun i => Vector.ofFn fun j => prev i j
    fun i j => best (cost b y i) (direct i j)
      (((List.finRange n).filter fun k => decide (Step b i k ∧ Endpoints b k j)).map
        fun k => k :: (table.get k).get j)

theorem routes_valid (d : ℕ) {i j : Fin n} (e : Endpoints b i j) :
    Chain b i j (routes b y d i j) := by
  have base : Chain b i j (direct i j) := by
    unfold direct
    split
    next h => exact h
    next h => exact ⟨e.resolve_left h, rfl⟩
  induction d generalizing i with
  | zero => exact base
  | succ d ih =>
    rw [routes]
    dsimp only
    generalize h : List.map _ _ = l
    rcases (best_spec (cost b y i) (direct i j) l).1 with he|he
    · rw [he]; exact base
    · have hm := he
      rw [← h] at hm
      obtain ⟨k,hk,hk'⟩ := List.mem_map.mp hm
      have hk := of_decide_eq_true (List.mem_filter.mp hk).2
      rw [← h, ← hk', Chain]
      refine ⟨hk.1, ?_⟩
      simp only [Vector.get_ofFn]
      apply ih hk.2
      unfold direct
      split
      next h => exact h
      next h => exact ⟨hk.2.resolve_left h, rfl⟩

theorem routes_min (d : ℕ) {i j : Fin n} {s : List (Fin n)}
    (h : Chain b i j s) (hl : s.length ≤ d) :
    cost b y i (routes b y d i j) ≤ cost b y i s := by
  induction d generalizing i s with
  | zero =>
    have hs : s = [] := by simpa using hl
    subst s
    change i = j at h
    simp [routes, direct,h]
  | succ d ih =>
    rw [routes]
    dsimp only
    generalize he : List.map _ _ = l
    have hbest := best_spec (cost b y i) (direct i j) l
    cases s with
    | nil =>
      change i = j at h
      exact hbest.2.1.trans (by simp [direct,h])
    | cons k s =>
      rw [Chain] at h
      have hm : k :: routes b y d k j ∈ l := by
        rw [← he]
        exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k,
          decide_eq_true ⟨h.1,(chain_bounds b h.2).1⟩⟩, by simp⟩
      apply (hbest.2.2 _ hm).trans
      simp only [cost]
      exact add_le_add_right (ih h.2 (by simpa using hl)) _

end Mix722
