/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LowTrace

namespace FlatnessBits.LowHistory
open LowTrace
open MarkerQueue (Packet)
open LowBatch (compiled)
open QueueFields (Output)
local instance selected : ReturnControl.Driver := compiled
variable {k : ℕ}

def requested (p : Packet k) (hn : p.val ≠ []) :=
  queries k (FrameCursor.read k p.val (FrameCursor.present hn)).1
    (FrameCursor.active (FrameCursor.head p hn))

theorem move (v : PathCursor.View) (tail : Bits) (i : ℕ) (h : FrameCursor.Good k v tail)
    {xs : Bits} {u : ℕ} (he : TransferLoop.move k v tail i h = some (xs, u)) :
    ∃ c, Bill k (queries k v (FrameCursor.active h)) c ∧
      i + c + 2*xs.length + 4 ≤ u := by
  unfold TransferLoop.move at he
  rcases hv : ReturnControl.visit k v (FrameCursor.active h) with _|⟨a, t⟩ <;> rw [hv] at he
  · contradiction
  obtain ⟨c, hc, ht⟩ := visit v _ hv
  refine ⟨c, hc, ?_⟩
  cases a <;>
    simp only [Option.map_some, VisitTransfer.sent, VisitTransfer.word,
      VisitTransfer.elapsed, Option.some.injEq, Prod.mk.injEq] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;> simp only [List.length_cons, List.length_append] <;> omega

theorem step {p : Packet k} {hn : p.val ≠ []} {xs : Bits} {u : ℕ}
    (he : TransferLoop.step p hn = some (xs, u)) :
    ∃ c, Bill k (requested p hn) c ∧ c+2*xs.length+4 ≤ u := by
  obtain ⟨c, hc, hu⟩ := move _ _ _ (FrameCursor.head p hn) he
  exact ⟨c, hc, by omega⟩

/-- The list of batches is fixed by the steps, not picked to
satisfy the bound. Terminal gates contribute no batch. -/
inductive Route (k : ℕ) : Bits → Bits → ℕ → List Bits → List Output → Prop
  | stop (xs bs : Bits) (t : ℕ) (hr : FrameGate.route xs = some (.inl bs, t)) :
      Route k xs bs t [] []
  | next (p : Packet k) (hn : p.val ≠ []) (xs bs : Bits) (u t : ℕ)
      (ws : List Bits) (qs : List Output)
      (hs : TransferLoop.step p hn = some (xs, u)) (later : Route k xs bs t ws qs) :
      Route k (true::p.val) bs (4+u+t) (xs::ws) (requested p hn ++ qs)

theorem trace {xs bs : Bits} {t : ℕ} {ws : List Bits}
    (h : TransferLedger.Path k xs bs t ws) : ∃ qs, Route k xs bs t ws qs := by
  induction h with
  | stop _ _ _ hr => exact ⟨_, .stop _ _ _ hr⟩
  | next p hn _ _ _ _ _ hs _ ih =>
    obtain ⟨qs, hq⟩ := ih
    exact ⟨_, .next p hn _ _ _ _ _ _ hs hq⟩

theorem replay {xs bs : Bits} {t : ℕ} {ws : List Bits} {qs : List Output}
    (h : Route k xs bs t ws qs) : TransferLedger.Path k xs bs t ws := by
  induction h with
  | stop _ _ _ hr => exact .stop _ _ _ hr
  | next p hn _ _ _ _ _ _ hs _ ih => exact .next p hn _ _ _ _ _ hs ih

theorem cost {xs bs : Bits} {t : ℕ} {ws : List Bits} {qs : List Output}
    (h : Route k xs bs t ws qs) :
    ∃ c, Bill k qs c ∧ c+2*TransferLedger.volume ws+8*ws.length+2*bs.length+2 ≤ t := by
  induction h with
  | stop _ _ _ hr => exact ⟨0, .nil, by simpa [TransferLedger.volume] using TransferLedger.exit_paid hr⟩
  | next p hn _ _ _ _ _ _ hs _ ih =>
    obtain ⟨c, hc, hu⟩ := step hs
    obtain ⟨b, hb, ht⟩ := ih
    refine ⟨_, combine hc hb, ?_⟩
    simp only [TransferLedger.volume, List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
    omega

end FlatnessBits.LowHistory

namespace FlatnessBits.LowHistory
open LowTrace SystemReader Polynomial
open LowBatch (prepare compiled)
open QueueFields (Output)
attribute [local instance] selected

/-- Initial batch followed by all the recursive batches in order. -/
inductive Log (s : Input) (bs : Bits) : ℕ → List Bits → List Output → Prop
  | start (a : LiftPath.Answer s.n) (d : ℕ) (y : Sum Bits Bits) (j t : ℕ)
      (ws : List Bits) (qs : List Output)
      (hd : DirectInitial.initial s.A s.b s.encode rfl = some (a, d))
      (hj : ReturnControl.seed a.toList = some (y, j))
      (hr : Route s.n (QueueReturn.wire y) bs t ws qs) :
      Log s bs (MarkerHeader.cost s+(d+(j+2+t))) ws (prepare ([], 0) a.toList::qs)

theorem record (s : Input) {bs : Bits} {w : ℕ}
    (he : LowSearch.solve s.n s.encode ⟨s, rfl, le_rfl⟩ = some (bs, w)) :
    ∃ ws qs, Log s bs w ws qs := by
  obtain ⟨a, d, y, j, t, ws, hd, hj, hw, rfl⟩ := @ChildLedger.start_run selected s bs w he
  obtain ⟨qs, hr⟩ := trace hw
  exact ⟨_, _, .start a d y j t ws qs hd hj hr⟩

private theorem enter [driver : ReturnControl.Driver] (s : Input)
    {bs : Bits} {a : LiftPath.Answer s.n} {d j t : ℕ} {y : Sum Bits Bits} {ws : List Bits}
    (hd : DirectInitial.initial s.A s.b s.encode rfl = some (a, d))
    (hj : @ReturnControl.seed driver s.n a.toList = some (y, j))
    (hr : @TransferLedger.Path driver s.n (QueueReturn.wire y) bs t ws) :
    @TransferLoop.solve driver s.n s.encode ⟨s, rfl, le_rfl⟩ =
      some (bs, MarkerHeader.cost s+(d+(j+2+t))) := by
    have hh := FrameGate.valid (ReturnControl.seed_good s a (WireStart.legal _ _ _ hd) hj)
    have hp : TransferLedger.Path s.n (FrameGate.tag y).1 bs t ws := by
      rw [VisitTransfer.tagged]
      exact hr
    have hv := TransferLedger.run hh hp
    apply TransferLoop.written s le_rfl hd
    rw [TransferLoop.resume]
    split <;> rename_i e <;> rw [hj] at e <;> cases e
    dsimp only
    rw [hv, VisitTransfer.tagged]
    rfl

theorem run {s : Input} {bs : Bits} {w : ℕ} {ws : List Bits} {qs : List Output}
    (h : Log s bs w ws qs) :
    LowSearch.solve s.n s.encode ⟨s, rfl, le_rfl⟩ = some (bs, w) := by
  cases h with
  | start a d y j t zs qs hd hj hr =>
    exact @enter selected s bs a d j t y ws hd hj (replay hr)

private theorem combine_bound {l h u z n o t : ℕ} (d j : ℕ)
    (hs : l < h) (hc : u + 2 * z + 8 * n + 2 * o + 2 ≤ t) :
    l + (j+u) + 2 * z + 8 * n + 2 * o + 4 < h + (d + (j+2+t)) := by omega

theorem balance {s : Input} {bs : Bits} {w : ℕ} {ws : List Bits} {qs : List Output}
    (h : Log s bs w ws qs) :
    qs ≠ [] ∧ ∃ c, Bill s.n qs c ∧ 5*volume qs+4*qs.length ≤ c ∧
      s.encode.length + c + 2*TransferLedger.volume ws + 8*ws.length + 2*bs.length + 4 < w := by
  cases h with
  | start a d y j t zs qs hd hj hr =>
    have h₀ : Bill s.n [prepare ([], 0) a.toList] j :=
      paid ([], 0) a.toList (y := y) hj
    obtain ⟨u, hb, ht⟩ := cost hr
    have hr' := combine h₀ hb
    have hs : s.encode.length < MarkerHeader.cost s := PackedLeaf.system_paid s
    exact ⟨List.cons_ne_nil _ _, j+u, hr', bytes hr', combine_bound d j hs ht⟩

/-- Both the total traffic and the actual subtotal are bounded by
the polynomial in the original size, with no extra input promises. -/
theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w ws qs c,
    LowSearch.solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, w) ∧
    TapeEnd.valid A b z ∧ Log ⟨m, k, A, b⟩ (TapeReplay.encode z) w ws qs ∧ qs ≠ [] ∧
    Bill k qs c ∧ 5*volume qs+4*qs.length ≤ c ∧
    (system A b).length + c + 2*TransferLedger.volume ws + 8*ws.length +
      2*(TapeReplay.encode z).length + 4 < w ∧
    w + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f, hf⟩ := LowSearch.certified k
  refine ⟨f, ?_⟩
  intro m A b
  obtain ⟨z, w, _, he, _, hz, _, _, hw⟩ := hf A b
  obtain ⟨ws, qs, hr⟩ := record ⟨m, k, A, b⟩ he
  obtain ⟨hne, c, hc, hq, ht⟩ := balance hr
  exact ⟨z, w, ws, qs, c, he, hz, hr, hne, hc, hq, ht, hw⟩

end FlatnessBits.LowHistory
