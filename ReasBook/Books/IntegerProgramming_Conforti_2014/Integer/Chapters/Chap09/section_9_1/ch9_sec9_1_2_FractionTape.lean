/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionFold

/-! Project signed fields from a flat tape. Positions depend only on
the dimension and loop index, never on the arithmetic data. -/
namespace FlatnessBits.FractionTape
open Conforti96 MatrixProbe Stream Polynomial MatrixPackets FractionExpr
open BasisProducts (raw)
open RawAdd (Has)

abbrev Cell (d : ℕ) := Fin d × Fin d
def pos {n : ℕ} (c : Cell n) := c.1.val*n+c.2.val

def At {α : Type} (xs : List α) (i : ℕ) (x : α) :=
  ∃ l r, l.length = i ∧ xs = l ++ x :: r

theorem width {α β : Type} {k : ℕ} (f : α → List β) (h : ∀ a, (f a).length = k)
    (xs : List α) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem locate {α β : Type} {l : List α} {f : α → List β} {i j k : ℕ} {x : α} {y : β}
    (hx : At l i x) (h : ∀ a, (f a).length = k) (hy : At (f x) j y) :
    At (l.flatMap f) (i*k+j) y := by
  obtain ⟨a,b,ha,rfl⟩ := hx
  obtain ⟨c,d,hc,hd⟩ := hy
  refine ⟨a.flatMap f ++ c,d ++ b.flatMap f,?_,?_⟩
  · rw [List.length_append,width f h,ha,hc]
  · rw [List.flatMap_append,List.flatMap_cons,hd,List.append_assoc,List.append_assoc,List.cons_append]

variable {n : ℕ}

theorem cell (c : Cell n) : At (cells n) (pos c) c := by
  apply locate (x := c.1) (at_index id c.1) (fun _ ↦ by simp [ids])
  rw [ids,List.map_ofFn]
  exact at_index _ c.2

theorem place (c : Cell n) (k : Fin n) :
    At (BasisTerms.places n) (pos c*n+k.val) (c,k) := by
  apply locate (cell c) (fun _ ↦ by simp [ids])
  rw [ids,List.map_ofFn]
  exact at_index _ k

theorem probe {l : List ℤ} {i : ℕ} {z : ℤ} (h : At l i z) :
    Has (l.flatMap integer) i z := by
  obtain ⟨a,b,ha,rfl⟩ := h
  apply found
  exact ⟨a,b.flatMap integer,ha,by simp⟩

def digits (x : Expr) := [num x,den x]

theorem read {l : List Expr} {i : ℕ} {x : Expr} (h : At l i x) :
    Has (l.flatMap raw) (i*2) (num x) ∧ Has (l.flatMap raw) (i*2+1) (den x) := by
  have he : l.flatMap raw = (l.flatMap digits).flatMap integer := by
    simp only [List.flatMap_assoc,digits,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  rw [he]
  exact ⟨probe (locate (f := digits) (k := 2) (j := 0) h (fun _ ↦ rfl) ⟨[],[den x],rfl,rfl⟩),
    probe (locate (f := digits) (k := 2) (j := 1) h (fun _ ↦ rfl) ⟨[num x],[],rfl,rfl⟩)⟩

theorem left {α : Type} {l : List α} {i : ℕ} {x : α} (h : At l i x) (r : List α) :
    At (l ++ r) i x := by
  obtain ⟨a,b,ha,rfl⟩ := h
  exact ⟨a,b ++ r,ha,by simp⟩

theorem right {α : Type} {l : List α} {i : ℕ} {x : α} (h : At l i x) (r : List α) :
    At (r ++ l) (r.length+i) x := by
  obtain ⟨a,b,ha,rfl⟩ := h
  exact ⟨r ++ a,b,by simp [ha],by simp⟩

theorem mapped {α β : Type} {l : List α} {i : ℕ} {x : α} (h : At l i x) (f : α → β) :
    At (l.map f) i (f x) := by
  obtain ⟨a,b,ha,rfl⟩ := h
  exact ⟨a.map f,b.map f,by simp [ha],by simp⟩

def loader (b : Block) : BitRoutine where
  code := program b
  fuel := fun l ↦ 1+l*(36*l+27)
  polynomial := ⟨1+X*(36*X+27),fun _ ↦ by simp⟩

theorem loaded {α : Type} {xs : Bits} {b : α → Block} {f : α → Bits}
    (l : List α) (hl : l.length ≤ xs.length)
    (h : ∀ i, Bounded (b i) xs (f i) (36*xs.length+27)) :
    (loader (blocks b l)).Emits xs (l.flatMap f) := by
  obtain ⟨v,hv,_⟩ := (grouped b f l h).finish
  exact ⟨v,run_mono hv (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1)⟩

theorem lower {α : Type} (l : List α) (f : α → Bits) (h : ∀ a, 0 < (f a).length) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := h a
    omega

end FlatnessBits.FractionTape
