/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReturnStep

namespace FlatnessBits.ReturnControl
variable [Driver]
open Driver (amp basic super)
open FrameGate (Valid)
open FrameEntry (packet gate valid state present Steps returns initial input)
open BatchLoop (Action)
open SystemReader LiftPath BranchTape
variable {k : ℕ}

theorem smaller {b : Bool} {ys : Bits} (h : Valid k (b::ys))
    (he : (gate b ys).1.pc ≠ 8) {a : Action k} {u : ℕ}
    (hs : step (packet h he) (present h he) = some (a, u)) :
    FrameGate.rank _ (valid a) < FrameGate.rank _ h := by
  obtain ⟨_, hh, _⟩ := paid (step_cost _ _) hs
  exact FrameEntry.smaller h he hh

def loop (k : ℕ) (b : Bool) (ys : Bits) (h : Valid k (b::ys)) : Option (Bits × ℕ) :=
  let g := gate b ys
  if he : g.1.pc = 8 then
    some (g.1.written.reverse, g.2)
  else
    match _hs : step (packet h he) (present h he) with
    | none => none
    | some (a, u) =>
      (loop k (state a).1 (state a).2 (valid a)).map fun z ↦ (z.1, g.2+u+z.2)
termination_by FrameGate.rank _ h
decreasing_by exact smaller h he _hs

theorem realize {t n : ℕ} {b : Bool} {ys bs : Bits} (hh : Steps k b ys bs t n)
    (h : Valid k (b::ys)) :
    ∃ v, loop k b ys h = some (bs, v) ∧ bs.length < v ∧ v ≤ amp k t := by
  induction hh with
  | done b ys bs v he =>
    have eq := returns he
    have hs : bs.length < v := FrameEntry.writes (Steps.done (k:=k) b ys bs v he)
    rw [loop, dif_pos (by rw [eq]), eq, List.reverse_reverse]
    exact ⟨v, rfl, hs, basic k v⟩
  | next b ys p hn a i u bs t n hr hs _ ih =>
    have eq := returns hr
    have he : (gate b ys).1.pc ≠ 8 := by rw [eq];exact (by decide : (9:ℕ) ≠ 8)
    have ep : packet h he = p := Subtype.ext (by change (gate b ys).1.left = _;rw [eq])
    obtain ⟨j, hj, hb⟩ := transfer (step_cost p hn) hs
    have hc : step (packet h he) (present h he) = some (a, j) := by
      subst p
      exact hj
    obtain ⟨v, hv, hl, hu⟩ := ih (valid a)
    rw [loop, dif_neg he]
    split <;> rename_i e <;> rw [hc] at e <;> cases e
    rw [hv, eq]
    exact ⟨i+j+v, rfl, by omega, (Nat.add_le_add (pad k i hb) hu).trans (super k _ _)⟩

end FlatnessBits.ReturnControl

namespace FlatnessBits.ReturnControl
variable [Driver]
open Driver (amp basic super)
open SystemReader LiftPath BranchTape
open FrameEntry (input initial)
variable {k : ℕ}

def seed (rs : Queue k) : Option (Sum Bits Bits × ℕ) :=
  match Driver.writers with
  | none => Driver.batch k (WireWriter.collect WireWriter.item rs)
  | some w => w.start rs

theorem seed_cost (rs : Queue k) : Related k (seed rs) (FrameCursor.seed rs) := by
  rw [seed]
  cases Driver.writers with
  | none =>
    unfold FrameCursor.seed
    exact collected WireWriter.item rs _
  | some w =>
    obtain ⟨y,t,u,ht,hu,hb⟩ := w.start_cost rs
    simp only [hu,ht,Related,true_and]
    exact hb

theorem seed_good (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a)
    {y : Sum Bits Bits} {t : ℕ} (he : seed a.toList = some (y, t)) : WireStart.Good s.n y := by
  obtain ⟨u, hu, _⟩ := paid (seed_cost _) he
  exact FrameCursor.seed_good s a ha hu

def resume (s : Input) (a : LiftPath.Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) : Option (Bits × ℕ) :=
  match he : seed a.toList with
  | none => none
  | some (y, t) =>
    (loop s.n (input y).1 (input y).2 (initial (seed_good s a ha he))).map
      fun z ↦ (z.1, t+z.2)

def start (s : Input) (xs : Bits) (h : xs = s.encode) : Option (Bits × ℕ) :=
  match he : DirectInitial.initial s.A s.b xs h with
  | none => none
  | some (a, t) => (resume s a (WireStart.legal s xs h he)).map fun v ↦ (v.1, t+v.2)

def solve (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (start z.1 xs (by
    obtain ⟨s, rfl, hs⟩ := h
    simp only [z, DirectHeader.decoded s k hs])).map (fun a ↦ (a.1, z.2+a.2))

theorem written (s : Input) (hs : s.n ≤ k) {a : Answer s.n} {t v : ℕ} {bs : Bits}
    (h : DirectInitial.initial s.A s.b s.encode rfl = some (a, t))
    (hv : resume s a (WireStart.legal _ _ _ h) = some (bs, v)) :
    solve k s.encode ⟨s, rfl, hs⟩ = some (bs, MarkerHeader.cost s+(t+v)) := by
  simp only [solve, DirectHeader.decoded s k hs]
  rw [start]
  split <;> rename_i he <;> rw [h] at he <;> cases he
  rw [hv]
  rfl

end FlatnessBits.ReturnControl

namespace FlatnessBits.ReturnControl
variable [Driver]
open Driver (amp basic super)
open SystemReader Polynomial
open FrameEntry (shorten start_tag input initial)

/-- The comparison includes the first queue and every subsequent return.
Other operations inherit the instruction subtotals of FrameEntry. -/
theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w q,
    solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, w) ∧
    FrameEntry.solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, q) ∧
    TapeEnd.valid A b z ∧ (system A b).length + (TapeReplay.encode z).length < w ∧
    w ≤ amp k q ∧ w + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f, hf⟩ := FrameGate.checked k
  obtain ⟨g,hg⟩ := Driver.composition k f
  refine ⟨g,?_⟩
  intro m A b
  obtain ⟨z, a, d, y, u, xs, i, t, zs, c, hd, hu, hm, hw, _, _, hz, _, hb⟩ := hf A b
  obtain ⟨v, n, hv, eq, hn⟩ := shorten (start_tag hm) hw
  let s : Input := ⟨m, k, A, b⟩
  have ha := WireStart.legal s s.encode rfl hd
  have hold : FrameEntry.resume s a ha = some (TapeReplay.encode z, u+v) := by
    rw [FrameEntry.resume]
    split <;> rename_i he <;> rw [hu] at he <;> cases he
    rw [FrameEntry.realize hv];rfl
  obtain ⟨j, hj, hju⟩ := transfer (seed_cost _) hu
  obtain ⟨w, hw', hl, hv'⟩ := ReturnControl.realize hv (initial (seed_good s a ha hj))
  have hr : resume s a ha = some (TapeReplay.encode z, j+w) := by
    rw [resume]
    split <;> rename_i he <;> rw [hj] at he <;> cases he
    rw [hw'];rfl
  have hp : (system A b).length < MarkerHeader.cost s := PackedLeaf.system_paid s
  change MarkerHeader.cost s + _ + _ ≤ _ at hb
  have hc := pad k (MarkerHeader.cost s) (pad k d
    ((Nat.add_le_add hju hv').trans (super k u v)))
  refine ⟨z, _, _, written s le_rfl hd hr, FrameEntry.written s le_rfl hd hold, hz, by omega, hc, ?_⟩
  rw [hg]
  refine ((Nat.add_le_add hc (basic k (TapeReplay.encode z).length)).trans (super _ _ _)).trans ?_
  apply increasing
  omega

end FlatnessBits.ReturnControl
