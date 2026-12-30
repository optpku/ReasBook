/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundingTrial

namespace FlatnessBits.SharpChoice
open Binary BitRoutine GraphJoin
open MatrixCommit (copyBits copy_spec)
open FieldBranch (branch selected)
attribute [local irreducible] TrialBits.le
variable {s x y : Bits} {f g b : BitRoutine} {v : Bool}

def choose (b f g : BitRoutine) :=
  (together b copyBits).seq (branch g f)

theorem taken (hb : b.Emits s [v]) (hf : f.Emits s x) (hg : g.Emits s y) :
    (choose b f g).Emits s (if v then x else y) := by
  refine chain (concat hb (copy_spec _)) (selected _ _ v ?_)
  cases v
  · exact hg
  · exact hf

abbrev Pair := BitRoutine × BitRoutine

def best (l r : Pair) : Pair :=
  let b := TrialBits.le r.1 l.1
  (choose b l.1 r.1, choose b l.2 r.2)

variable {α : Type} (score : α → ℚ) (value : α → Bits)

def Reads (s : Bits) (p : Pair) (a : α) :=
  p.1.Emits s (rational (score a)) ∧ p.2.Emits s (value a)

theorem compared {l r : Pair} {a c : α}
    (hl : Reads score value s l a) (hr : Reads score value s r c) :
    Reads score value s (best l r) (if score a < score c then c else a) := by
  have hb := TrialBits.compare hr.1 hl.1
  have hx := taken hb hl.1 hr.1
  have hy := taken hb hl.2 hr.2
  by_cases h : score a < score c
  · rw [if_pos h]
    rw [if_neg (by simpa using not_le_of_gt h)] at hx hy
    exact ⟨hx,hy⟩
  · rw [if_neg h]
    rw [if_pos (by simpa using le_of_not_gt h)] at hx hy
    exact ⟨hx,hy⟩

def fold (p : α → Pair) : α → List α → Pair
  | a, [] => p a
  | a, c :: xs => best (p a) (fold p c xs)

theorem maximum (p : α → Pair) (h : ∀ i, Reads score value s (p i) i)
    (a : α) (xs : List α) :
    ∃ i, (a :: xs).argmax score = some i ∧ Reads score value s (fold p a xs) i := by
  induction xs generalizing a with
  | nil => exact ⟨a,rfl,h a⟩
  | cons c xs ih =>
    obtain ⟨i,hi,hr⟩ := ih c
    refine ⟨_,?_,compared score value (h a) hr⟩
    rw [List.argmax_cons,hi]
    dsimp only
    split <;> rfl

end FlatnessBits.SharpChoice
