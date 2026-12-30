/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualCost

/-! Combine the three searches. A missing result stays undecided unless
all three searches have certified emptiness. A single witness suffices. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery
open scoped Matrix
variable {n : ℕ}

inductive Trial (n : ℕ)
  | hit (y : Vec n)
  | vacant
  | pending (E : State n)

def Sound (T : Set (V n)) : Trial n → Prop
  | .hit y => realVec y ∈ T
  | .vacant => T = ∅
  | .pending _ => True

def Closed : Trial n → Prop
  | .pending _ => False
  | _ => True

def write (q : Vec (n+1)) (D : ℕ) (s : Side) (t : Trial n × ℕ) :
    Option (Action (n+1)) × ℕ :=
  match t.1 with
  | .vacant => (some .inside,t.2+3)
  | .pending _ => (none,t.2+3)
  | .hit y =>
    let z := restoreCut q D s y
    (some z.1,t.2+3+z.2)

def Part (P : Set (V (n+1))) (q : Vec (n+1)) (D : ℕ) (s : Side) :
    Option (Action (n+1)) → Prop
  | some .inside => slice P q D s = ∅
  | some z => Separates P q z
  | none => True

lemma write_ok {P : Set (V (n+1))} {q : Vec (n+1)} {D : ℕ} {s : Side}
    {t : Trial n × ℕ} (h : Sound (slice P q D s) t.1) :
    Part P q D s (write q D s t).1 := by
  cases e : t.1 <;> rw [e] at h <;> simp only [write,e]
  · exact restore_ok h
  · exact h
  · trivial

lemma finished {t : Trial n × ℕ} (q : Vec (n+1)) (D : ℕ) (s : Side)
    (h : Closed t.1) : (write q D s t).1 ≠ none := by
  cases e : t.1 <;> rw [e] at h <;> simp [write,e,Closed] at h ⊢

lemma write_le {q : Vec (n+1)} {D W : ℕ} {s : Side} {t : Trial n × ℕ}
    (hw : t.2 ≤ W) (hy : ∀ y, t.1 = .hit y → rationalVector y ≤ t.2) :
    (write q D s t).2 ≤ W+3+restoreCost n (rationalVector q) D W := by
  cases e : t.1 <;> simp only [write,e]
  · exact Nat.add_le_add (Nat.add_le_add_right hw _) (restore_le q D s ((hy _ e).trans hw))
  all_goals exact (Nat.add_le_add_right hw _).trans (Nat.le_add_right _ _)

def pick (a b : Option (Action n)) : Option (Action n) :=
  match a,b with
  | some (.cut g v),_ => some (.cut g v)
  | _,some (.cut g v) => some (.cut g v)
  | some .inside,some .inside => some .inside
  | _,_ => none

def Checked (P : Set (V n)) (q : Vec n) (E : Prop) : Option (Action n) → Prop
  | some .inside => E
  | some z => Separates P q z
  | none => True

lemma pick_ok {P : Set (V n)} {q : Vec n} {E F : Prop} {a b : Option (Action n)}
    (ha : Checked P q E a) (hb : Checked P q F b) : Checked P q (E ∧ F) (pick a b) := by
  rcases a with _|(_|_|_|_|_) <;> rcases b with _|(_|_|_|_|_) <;>
    simp [pick,Checked,Separates] at * <;> tauto

lemma pick_done {P : Set (V n)} {q : Vec n} {E F : Prop} {a b : Option (Action n)}
    (ha : Checked P q E a) (hb : Checked P q F b) (h : a ≠ none) (g : b ≠ none) :
    pick a b ≠ none := by
  rcases a with _|(_|_|_|_|_) <;> rcases b with _|(_|_|_|_|_) <;>
    simp [pick,Checked,Separates] at *

def collect (k e L : ℕ) (q : Vec (n+1)) (f : Side → Option (Action (n+1)) × ℕ) :=
  let a := f .zero
  let b := f .plus
  let c := f .minus
  (pick a.1 (pick b.1 c.1),charge k e n L (rationalVector q)+a.2+b.2+c.2+6)

lemma collect_ok {P : Set (V (n+1))} {q : Vec (n+1)} {D : ℕ}
    (k e L : ℕ) (f : Side → Option (Action (n+1)) × ℕ)
    (hs : realVec q ∉ P ↔ ∃ s, (slice P q D s).Nonempty)
    (h : ∀ s, Part P q D s (f s).1) :
    (∀ z, (collect k e L q f).1 = some z → Separates P q z) ∧
    ((∀ s, (f s).1 ≠ none) → (collect k e L q f).1 ≠ none) := by
  have hh (s) : Checked P q (slice P q D s = ∅) (f s).1 := by
    have ht := h s
    cases he : (f s).1 <;> rw [he] at ht
    · trivial
    case some z => cases z <;> exact ht
  have hb := pick_ok (hh .plus) (hh .minus)
  have ha := pick_ok (hh .zero) hb
  constructor
  · intro z hz
    simp only [collect] at hz
    rw [hz] at ha
    cases z <;> try exact ha
    change realVec q ∈ P
    by_contra hn
    obtain ⟨s,hne⟩ := hs.mp hn
    exact hne.ne_empty (by cases s; exact ha.1; exact ha.2.1; exact ha.2.2)
  · intro h₁
    exact pick_done (hh .zero) hb (h₁ _) (pick_done (hh .plus) (hh .minus) (h₁ _) (h₁ _))

end EllipsoidCut.Grid.DualLevel
