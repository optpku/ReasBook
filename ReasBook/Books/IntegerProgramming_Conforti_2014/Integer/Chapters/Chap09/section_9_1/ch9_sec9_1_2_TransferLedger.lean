/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TransferSearch

/-! The list of words at gate entry is a proof object. Nothing retains
old queues in the executable loop. Every later word is paid for by the
transfer that writes it, even if the following gate ignores its suffix. -/
namespace FlatnessBits.TransferLedger
open FrameGate (Valid route restore_queue)
open TransferLoop (move step loop legal)
open MarkerQueue (Packet)
open ReturnControl (Driver)
variable [Driver] {k : ℕ}

theorem move_paid (v : PathCursor.View) (tail : Bits) (i : ℕ) (h : FrameCursor.Good k v tail)
    {xs : Bits} {u : ℕ} (he : move k v tail i h = some (xs, u)) :
    i + 2*xs.length + 4 ≤ u := by
  unfold move at he
  rcases hvisit : ReturnControl.visit k v (FrameCursor.active h) with _|⟨a, t⟩ <;>
    rw [hvisit] at he
  · contradiction
  cases a <;>
    simp only [Option.map_some, VisitTransfer.sent, VisitTransfer.word,
      VisitTransfer.elapsed, Option.some.injEq, Prod.mk.injEq] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;> simp only [List.length_cons, List.length_append] <;> omega

theorem paid {p : Packet k} {hn : p.val ≠ []} {xs : Bits} {u : ℕ}
    (he : step p hn = some (xs, u)) : 2*xs.length + 4 ≤ u := by
  have h := move_paid _ _ _ (FrameCursor.head p hn) he
  omega

inductive Path (k : ℕ) : Bits → Bits → ℕ → List Bits → Prop
  | stop (xs bs : Bits) (t : ℕ) (hr : route xs = some (.inl bs, t)) :
      Path k xs bs t []
  | next (p : Packet k) (hn : p.val ≠ []) (xs bs : Bits) (u t : ℕ) (ws : List Bits)
      (hs : step p hn = some (xs, u)) (later : Path k xs bs t ws) :
      Path k (true::p.val) bs (4+u+t) (xs::ws)

theorem records {xs bs : Bits} {t : ℕ} (h : Valid k xs)
    (he : loop k xs h = some (bs, t)) : ∃ ws, Path k xs bs t ws := by
  induction t using Nat.strong_induction_on generalizing xs with
  | h t ih =>
    rw [loop] at he
    split at he
    · contradiction
    · rename_i ys v hr
      cases he
      exact ⟨_, .stop _ _ _ hr⟩
    · rename_i ys i hr
      obtain ⟨hl, hn, rfl, rfl⟩ := restore_queue h hr
      let p : Packet k := ⟨ys, hl⟩
      dsimp only at he
      split at he
      · contradiction
      · rename_i zs u hs
        change step p hn = some (zs, u) at hs
        rcases hv : loop k zs (legal hs) with _|⟨as', v⟩ <;> rw [hv] at he
        · contradiction
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨ws, hw⟩ := ih v (by omega) _ hv
        exact ⟨_, .next p hn _ _ _ _ ws hs hw⟩

theorem run {xs bs : Bits} {t : ℕ} {ws : List Bits} (h : Valid k xs)
    (hp : Path k xs bs t ws) : loop k xs h = some (bs, t) := by
  induction hp with
  | stop xs bs t hr =>
    rw [loop]
    split <;> rename_i e <;> rw [hr] at e <;> cases e
    rfl
  | next p hn xs bs u t ws hs _ ih =>
    rw [loop]
    split <;> rename_i e <;> rw [FrameGate.busy hn] at e <;> cases e
    dsimp only
    split <;> rename_i e <;> change step p hn = _ at e <;> rw [hs] at e <;> cases e
    rw [ih (legal hs)]
    rfl

omit [Driver] in
theorem exit_paid {xs bs : Bits} {t : ℕ} (hr : route xs = some (.inl bs, t)) :
    2*bs.length + 2 ≤ t := by
  match xs with
  | [] => rw [FrameGate.invalid] at hr;cases hr
  | false::ys => rw [FrameGate.done] at hr;cases hr;omega
  | [true] => rw [FrameGate.exhausted] at hr;cases hr;decide
  | true::b::ys => rw [FrameGate.busy (List.cons_ne_nil _ _)] at hr;cases hr

def volume (ws : List Bits) := (ws.map List.length).sum

theorem bound {xs bs : Bits} {t : ℕ} {ws : List Bits} (hp : Path k xs bs t ws) :
    2*volume ws + 8*ws.length + 2*bs.length + 2 ≤ t := by
  induction hp with
  | stop xs bs t hr => simpa [volume] using exit_paid hr
  | next p hn xs bs u t ws hs _ ih =>
    have := paid hs
    simp only [volume, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

end FlatnessBits.TransferLedger

namespace FlatnessBits.TransferLedger
open LiftPath BranchTape SystemReader Polynomial
open ReturnControl (compiled)
local instance chosen : ReturnControl.Driver := compiled

theorem seed_writes {k : ℕ} (rs : Queue k) {y : Sum Bits Bits} {c : ℕ}
    (he : ReturnControl.seed rs = some (y, c)) : (QueueReturn.wire y).length < c := by
  let a := WireWriter.collect WireWriter.item rs
  have hv : PackedLeaf.Valid k a.1 := by
    obtain ⟨t, ht, _⟩ := QueueOutput.certified rs
    refine ⟨rs, ?_⟩
    unfold QueueOutput.emit at ht
    simp only [a, WireWriter.collect_eq, WireWriter.item_eq, ht]
  obtain ⟨z, t, u, _, hp, hw, _⟩ := QueueReturn.timed _ hv
  change (QueueReturn.process k a.1).map (fun b ↦ (b.1, a.2+b.2)) = some (y, c) at he
  rw [hp] at he
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact Nat.lt_of_lt_of_le hw (Nat.le_add_left _ _)

/-- All the gate inputs, including the first, with charges from precisely
the run that produced them. The logical trace need not be stored. -/
inductive History (s : Input) (bs : Bits) : ℕ → List Bits → Prop
  | start (a : Answer s.n) (y : Sum Bits Bits) (d j t : ℕ) (ws : List Bits)
      (hd : DirectInitial.initial s.A s.b s.encode rfl = some (a, d))
      (hj : ReturnControl.seed a.toList = some (y, j))
      (hp : Path s.n (QueueReturn.wire y) bs t ws) :
      History s bs (MarkerHeader.cost s+(d+(j+2+t))) (QueueReturn.wire y::ws)

theorem history (s : Input) {w : ℕ} {bs : Bits}
    (he : TransferSearch.solve s.n s.encode ⟨s, rfl, le_rfl⟩ = some (bs, w)) :
    ∃ ws, History s bs w ws := by
  simp only [TransferSearch.solve, TransferLoop.solve, DirectHeader.decoded s s.n le_rfl] at he
  rw [TransferLoop.start] at he
  split at he
  · contradiction
  · rename_i a d hd
    rw [TransferLoop.resume] at he
    split at he
    · contradiction
    · rename_i y j hj
      have hh := FrameGate.valid (ReturnControl.seed_good s a (WireStart.legal _ _ _ hd) hj)
      dsimp only at he
      rcases hv : TransferLoop.loop s.n (FrameGate.tag y).1 hh with _ | ⟨zs, t⟩ <;> rw [hv] at he
      · contradiction
      rw [VisitTransfer.tagged] at he
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ws, hw⟩ := records hh hv
      rw [VisitTransfer.tagged] at hw
      exact ⟨_, .start _ _ _ _ _ ws hd hj hw⟩

theorem replay {s : Input} {bs : Bits} {w : ℕ} {ws : List Bits} (h : History s bs w ws) :
    TransferSearch.solve s.n s.encode ⟨s, rfl, le_rfl⟩ = some (bs, w) := by
  cases h with
  | start a y d j t zs hd hj hp =>
    have hh := FrameGate.valid (ReturnControl.seed_good s a (WireStart.legal _ _ _ hd) hj)
    have hpath : Path s.n (FrameGate.tag y).1 bs t zs := by rw [VisitTransfer.tagged];exact hp
    have hv := run hh hpath
    apply TransferLoop.written s le_rfl hd
    rw [TransferLoop.resume]
    split <;> rename_i e <;> rw [hj] at e <;> cases e
    dsimp only
    rw [hv, VisitTransfer.tagged]
    rfl

theorem paid_history {s : Input} {bs : Bits} {w : ℕ} {ws : List Bits} (h : History s bs w ws) :
    0 < ws.length ∧ s.encode.length + volume ws + 4*ws.length + bs.length < w := by
  cases h with
  | start a y d j t zs hd hj hp =>
    have hj' := seed_writes _ hj
    have hs : s.encode.length < MarkerHeader.cost s := PackedLeaf.system_paid s
    have ht := bound hp
    simp only [volume, List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
    constructor <;> omega

theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w ws,
    TransferSearch.solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, w) ∧
    TapeEnd.valid A b z ∧ History ⟨m, k, A, b⟩ (TapeReplay.encode z) w ws ∧
    0 < ws.length ∧ (system A b).length + volume ws + 4*ws.length + (TapeReplay.encode z).length < w ∧
    w + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f, hf⟩ := TransferSearch.certified k
  refine ⟨f, ?_⟩
  intro m A b
  obtain ⟨z, w, _, he, _, hz, _, _, hb⟩ := hf A b
  obtain ⟨ws, hw⟩ := history ⟨m, k, A, b⟩ he
  exact ⟨z, w, ws, he, hz, hw, (paid_history hw).1, (paid_history hw).2, hb⟩

end FlatnessBits.TransferLedger
