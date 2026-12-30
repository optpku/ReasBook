/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LowSearch

/-! Proof-only replay of all batch inputs, including a direction that
produces no children. A point dispatch has no batch. No trace is
stored by the actual solver. -/
namespace FlatnessBits.LowTrace
open LowBatch BranchTape SystemReader
open ChildBatch (prefixWord)
open QueueFields (Output)
open PathCursor (View Active Legal answer legal body_ok prefix_ok)
local instance selected : ReturnControl.Driver := compiled
variable {k : ℕ}

/-- Each debit can be reproduced from a prepared input and a
successful machine execution. The final unit reads its tag. -/
inductive Bill (k : ℕ) : List Output → ℕ → Prop
  | nil : Bill k [] 0
  | add (a : Output) (y : Sum Bits Bits) (u : ℕ) {xs : List Output} {c : ℕ}
      (prep : 5*a.1.length+3 ≤ a.2)
      (run : IndexedCode.compute (LowPacket.machine k) a.1 = some (QueueReturn.wire y, u))
      (rest : Bill k xs c) : Bill k (a::xs) (a.2+u+1+c)

theorem unique {xs : List Output} {a b : ℕ} (ha : Bill k xs a) (hb : Bill k xs b) :
    a = b := by
  induction ha generalizing b with
  | nil => cases hb;rfl
  | add x y u _ he _ ih =>
    cases hb with
    | add _ _ _ _ hj hs =>
      have hu := (Prod.mk.inj (Option.some.inj (he.symm.trans hj))).2
      rw [hu, ih hs]

theorem combine {xs ys : List Output} {a b : ℕ} (ha : Bill k xs a) (hb : Bill k ys b) :
    Bill k (xs ++ ys) (a+b) := by
  induction ha with
  | nil => simpa using hb
  | add x y u hp he _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .add x y u hp he ih

def volume (xs : List Output) := (xs.map (fun x ↦ x.1.length)).sum

theorem bytes {xs : List Output} {t : ℕ} (h : Bill k xs t) :
    5*volume xs+4*xs.length ≤ t := by
  induction h with
  | nil => exact le_rfl
  | add _ _ _ hp _ _ ih =>
    simp only [volume, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem paid {d : ℕ} (p : Output) (rs : Queue d) {y : Sum Bits Bits} {t : ℕ}
    (h : process k (prepare p rs) = some (y, t)) :
    Bill k [prepare p rs] t := by
  have hs := (prepared p rs).2.1
  rw [← (prepared p rs).1] at hs
  unfold process at h
  obtain ⟨⟨ys, u⟩, hu, hx⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z, v⟩, hv, he⟩ := Option.bind_eq_some_iff.mp hx
  have hz : ys = QueueReturn.wire z ∧ v = 1 := by
    match ys with
    | [] => cases hv
    | false::bs => cases hv;exact ⟨rfl, rfl⟩
    | true::bs => cases hv;exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hz
  cases he
  exact Bill.add _ _ _ (by omega) hu .nil

def dir (k : ℕ) (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw) (xs : Bits) :
    List Output :=
  match ReadSystem.many CompactSigned.int s.n xs with
  | none => []
  | some (d, tail, _) =>
    match TagReader.finish tail, PathCarry.children s d with
    | some _, some (rs, _) => [prepare (prefixWord k s raw h rs) rs]
    | _, _ => []

theorem direction (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw) (xs : Bits)
    {y : Sum Bits Bits} {t : ℕ} (he : ReturnControl.direction k s raw h xs = some (y, t)) :
    ∃ u, Bill k (dir k s raw h xs) u ∧ u ≤ t := by
  rw [ReturnControl.direction] at he
  obtain ⟨⟨d, tail, i⟩, hd, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨j, hj, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨rs, v⟩, hr, he⟩ := Option.bind_eq_some_iff.mp he
  simp only [dir, hd, hj, hr]
  dsimp only at he
  rcases hb : ReturnControl.batch k s raw h rs with _|⟨z, u⟩ <;> rw [hb] at he
  · contradiction
  cases he
  exact ⟨u, paid (prefixWord k s raw h rs) rs (k := k) (y := z) hb, Nat.le_add_left _ _⟩

def request (k : ℕ) (v : View) (h : Active k v) (xs : Bits) : List Output :=
  match TagReader.tag xs with
  | some (true, bs, _) => dir k (FieldSystem.pack v.body (body_ok h)) v.raw (prefix_ok h) bs
  | _ => []

theorem dispatch (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs)
    {y : Sum Bits Bits} {t : ℕ} (he : ReturnControl.dispatch k v h xs hl = some (y, t)) :
    ∃ u, Bill k (request k v h xs) u ∧ u ≤ t := by
  rw [ReturnControl.dispatch] at he
  split at he
  · contradiction
  · rename_i _ _ e
    simp only [request, e]
    exact ⟨0, .nil, Nat.zero_le _⟩
  · rename_i bs j e
    simp only [request, e]
    rcases hb : ReturnControl.branch k v h bs with _|⟨z, u⟩ <;> rw [hb] at he
    · contradiction
    cases he
    obtain ⟨a, ha, hb'⟩ := direction _ _ (prefix_ok h) bs hb
    exact ⟨a, ha, hb'.trans (Nat.le_add_left _ _)⟩

def queries (k : ℕ) (v : View) (h : Active k v) : List Output :=
  match answer k v h with
  | none => []
  | some (xs, _) => request k v h xs

theorem visit (v : View) (h : Active k v) {y : Sum Bits Bits} {t : ℕ}
    (he : ReturnControl.visit k v h = some (y, t)) :
    ∃ u, Bill k (queries k v h) u ∧ u ≤ t := by
  rw [ReturnControl.visit] at he
  split at he
  · contradiction
  · rename_i xs j e
    simp only [queries, e]
    rcases hd : ReturnControl.dispatch k v h xs (legal h e) with _|⟨z, u⟩ <;> rw [hd] at he
    · contradiction
    cases he
    obtain ⟨a, ha, hb⟩ := dispatch v h xs _ hd
    exact ⟨a, ha, hb.trans (Nat.le_add_left _ _)⟩

end FlatnessBits.LowTrace
