/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Layers

/-! The external graph uses addresses of slots as arc names, so parallel
arcs are distinguishable. There are n start slots and n² finish slots.
Only the paths table is private to the reduction. -/
namespace Mix722.Machine
open EncodingSize EllipsoidCut.Grid
variable {n : ℕ}

abbrev Label (n : ℕ) := Fin n ⊕ (Fin n × Fin n)
abbrev Edge (n : ℕ) := Fin (n+2) × Fin (n+2) × ℚ

structure Image (n : ℕ) where
  nodes : ℕ
  source : Fin (n+2)
  target : Fin (n+2)
  starts : Vector (Option (Edge n)) n
  ends : Vector (Vector (Option (Edge n)) n) n

def Image.lookup (g : Image n) : Label n → Option (Edge n)
  | .inl i => g.starts.get i
  | .inr (i,j) => (g.ends.get i).get j

variable (b : Fin n → ℚ) (y : Fin (n+1) → ℚ) (wrap : Bool)

def tag : Arc b → Label n
  | .inl i => .inl i.val
  | .inr p => .inr p.val

lemma tag_inj : Function.Injective (tag b) := by
  intro a c
  cases a <;> cases c <;> simp [tag] <;> exact Subtype.ext

def packet (a : Arc b) : Edge n := (source b a,target b wrap a,weight b y wrap a)

def Exact (g : Image n) : Prop :=
  g.nodes = n+2 ∧ g.source = 0 ∧ g.target = (if wrap then 0 else 1) ∧
  (∀ a, g.lookup (tag b a) = some (packet b y wrap a)) ∧
  ∀ l e, g.lookup l = some e → ∃ a, tag b a = l ∧ packet b y wrap a = e

def positive (i : Fin n) := below (Cell.read 0) (frac b i)

@[simp] lemma positive_ok (i : Fin n) : (positive b i).1 = true ↔ 0 < f b i := by
  simp [positive,Cell.read]

lemma positive_work (i : Fin n) : (positive b i).2 ≤ compareBill (size b y) :=
  below_work (Cell.read_safe ((show rational 0 ≤ 2 by decide).trans (by unfold wide; omega)))
    (frac_wide b y i)

def startSlot (L : ℕ) (i : Fin n) : Option (Edge n) × ℕ :=
  let g := positive b i
  if g.1 then
    let c := first b y i
    (some (0,i.succ.succ,c.val),traffic L+g.2+c.work)
  else (none,traffic L+g.2)

def endSlot (L : ℕ) (T : Table n) (i j : Fin n) : Option (Edge n) × ℕ :=
  let g := positive b i
  let h := endTest b i j
  let w := traffic L+g.2+h.2
  if g.1 && h.1 then
    let c := last b y wrap i j (atPair T i j)
    (some (i.succ.succ,if wrap then 0 else 1,c.val),w+c.work)
  else (none,w)

def emit (L : ℕ) (T : Table n) : Image n × ℕ :=
  let a := collect L (startSlot b y L)
  let c := collect L fun i => collect L (endSlot b y wrap L T i)
  (⟨n+2,0,if wrap then 0 else 1,a.1,c.1⟩,3*indexBits L+a.2+c.2)

lemma emit_exact (L : ℕ) (T : Table n)
    (ht : ∀ i j, atPair T i j = routes b y n i j) :
    Exact b y wrap (emit b y wrap L T).1 := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · rintro (⟨i,hi⟩|⟨⟨i,j⟩,hi,hj⟩)
    · simp [Image.lookup,emit,tag,startSlot,packet,source,target,weight,hi]
    · simp [Image.lookup,emit,tag,endSlot,packet,source,target,weight,hi,hj,ht]
  · rintro (i|⟨i,j⟩) e he
    · simp only [Image.lookup,emit,collect_get,startSlot] at he
      split at he
      next h =>
        refine ⟨.inl ⟨i,(positive_ok b i).mp h⟩,rfl,?_⟩
        simpa [packet,source,target,weight] using he
      contradiction
    · simp only [Image.lookup,emit,collect_get,endSlot] at he
      split at he
      next h =>
        rw [Bool.and_eq_true,positive_ok,end_ok] at h
        refine ⟨.inr ⟨(i,j),h⟩,rfl,?_⟩
        simpa [packet,source,target,weight,ht] using he
      contradiction

def slotWork (L : ℕ) := traffic L + compareBill L + compareBill L + Cell.cap (wide L)
def emitWork (L : ℕ) := 3*indexBits L + batch L (slotWork L) + batch L (batch L (slotWork L))

lemma emit_work (T : Table n) (ht : ∀ i j, (atPair T i j).length ≤ n+1) :
    (emit b y wrap (size b y) T).2 ≤ emitWork (size b y) := by
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    refine collect_work (n_le b y) fun i => ?_
    have hp := positive_work b y i
    have hf := (first_safe b y i).2
    unfold startSlot slotWork
    dsimp only
    split <;> dsimp only <;> omega
  · refine collect_work (n_le b y) fun i => collect_work (n_le b y) fun j => ?_
    have hp := positive_work b y i
    have he := end_work b y i j
    have ht' := (last_safe b y wrap i j (ht i j)).2
    unfold endSlot slotWork
    dsimp only
    split <;> dsimp only <;> omega

lemma weight_width (a : Arc b) : rational (weight b y wrap a) ≤ wide (size b y) := by
  cases a with
  | inl i =>
    rw [weight,← first_val]
    exact (first_safe b y _).1
  | inr p =>
    rw [weight,← last_val]
    have ht := (layers_spec b y).2.1 p.val.1 p.val.2
    rw [layers_eq] at ht
    exact (last_safe b y wrap _ _ ht).1

end Mix722.Machine
