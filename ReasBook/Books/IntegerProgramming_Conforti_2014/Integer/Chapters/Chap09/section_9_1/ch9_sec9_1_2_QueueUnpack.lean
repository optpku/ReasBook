/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueGate

/-! Recover a typed residual directly from the separately framed fields.
The subtotal counts reader executions only. Tuple assembly, converting digits
and sequencing the parsers here are host operations. -/
namespace FlatnessBits.QueueUnpack
open LiftPath Binary QueueLayout ReadSystem Polynomial
open QueueBlocks (data)

def payload : Parser Bits := fun xs ↦
  ReadDigits.trace ReadDigits.code (2 * xs.length) ⟨3, xs, [], []⟩

theorem raw (a tail : Bits) :
    payload (frame a ++ tail) = some (a, tail, 3 * a.length + 2) := by
  unfold payload
  rw [ResidualFrame.payload _ _ _ _ (by rw [List.length_append, SystemFrames.frame_length]; omega)]
  rfl

def read (k : ℕ) (ticks xs : Bits) : Option (Option (Bits × Residual k × Bits) × ℕ) := do
  let (head, t) ← QueueFront.decode ticks (payload xs)
  match head with
  | none => return (none, t)
  | some (ys, m, y) =>
    let (n, z, u) ← ReadDigits.nat y
    let (a, s, i) ← payload z
    let (b, last, j) ← payload s
    let (rows, [], v) ← many (many ReducedInput.fraction n) m a | none
    let (rhs, [], w) ← many ReducedInput.fraction m b | none
    let (p, zs, l) ← ResidualPath.parse n k last
    let (e, tail, c) ← ResidualFrame.parse zs
    return (some (ys, ⟨⟨m, n, Matrix.of rows, rhs⟩, e, p⟩, tail), t + u + i + j + v + w + l + c)

theorem empty (k : ℕ) (ticks : Bits) :
    read k ticks (frame [true]) = some (none, 5) := by
  change read k ticks (frame [true] ++ []) = _
  rw [read, raw]
  rfl

theorem header {ticks ys : Bits} (hw : ys.length = ticks.length) (m : ℕ) (tail : Bits) :
    QueueFront.decode ticks (payload (frame (QueueHeader.output ys m) ++ tail)) =
      some (some (ys, m, tail), 3 * (QueueHeader.output ys m).length + 2) := by
  have hf : m.bits.foldr Nat.bit 0 = m := by
    induction m using Nat.binaryRec' with
    | zero => rfl
    | bit b k h ih => rw [Nat.bits_append_bit k b h, List.foldr_cons, ih]
  rw [raw]
  simp only [QueueFront.decode, QueueHeader.output, Option.bind_eq_bind, Option.bind_some,
    List.append_assoc, Bool.false_eq_true, if_false, ← hw, List.take_left, List.drop_left,
    List.singleton_append, hf]
  rfl

theorem vectors (n : ℕ) :
    PolyReader.Reads (many ReducedInput.fraction n) (@rationals n) ReducedInput.limit := by
  apply PolyReader.many_spec (put := rational)
  intro q xs
  obtain ⟨t, ht, hb⟩ := ReducedInput.polynomial q xs
  exact ⟨t, ht, hb.trans (Nat.le_mul_of_pos_left _ (by rw [rational_length]; omega))⟩

theorem rows (s : SystemReader.Input) :
    ∃ v, many (many ReducedInput.fraction s.n) s.m (data (entries s)) =
      some ((fun i ↦ s.A i), [], v) ∧
      v ≤ (data (entries s)).length * ReducedInput.limit.eval (data (entries s)).length := by
  obtain ⟨v, hv, hb⟩ := PolyReader.many_spec (vectors s.n) s.m (fun i ↦ s.A i) []
  refine ⟨v, ?_, ?_⟩
  · simpa only [data, entries, List.flatMap_assoc, rationals, List.append_nil] using hv
  · simpa only [data, entries, List.flatMap_assoc, rationals] using hb

noncomputable def budget : Polynomial ℕ := 2 * X + 2 * (X * ReducedInput.limit)

theorem recover {k : ℕ} {ticks ys : Bits} (hw : ys.length = ticks.length)
    (r : Residual k) (tail : Bits) :
    let xs := output ys r.s (suffixOf r tail)
    ∃ t, read k ticks xs = some (some (ys, r, tail), t) ∧ t ≤ budget.eval xs.length := by
  intro xs
  obtain ⟨v, hv, bv⟩ := rows r.s
  obtain ⟨w, hw', bw⟩ := vectors r.s.m r.s.b []
  rw [List.append_nil] at hw'
  change many ReducedInput.fraction r.s.m (data (rhs r.s)) = _ at hw'
  change w ≤ (data (rhs r.s)).length * ReducedInput.limit.eval (data (rhs r.s)).length at bw
  obtain ⟨l, hl, bl⟩ := ResidualPath.reads _ _ r.path (ResidualFrame.pack r.ellipsoid ++ tail)
  refine ⟨3 * (QueueHeader.output ys r.s.m).length + 2 + (3 * r.s.n.size + 2) +
    (3 * (data (entries r.s)).length + 2) + (3 * (data (rhs r.s)).length + 2) +
    v + w + l + (3 * r.ellipsoid.elim 0 List.length + 4), ?_, ?_⟩
  · simp only [xs, output, QueuePair.header, QueueBlocks.output, suffixOf, List.append_assoc,
      read]
    rw [header hw]
    simp only [Option.bind_eq_bind, Option.bind_some, ReadDigits.nat_spec, raw,
      hv, hw', hl, ResidualFrame.exact]
    rfl
  · have hx : xs.length = 2 * (QueueHeader.output ys r.s.m).length + 1 +
        (2 * r.s.n.size + 1) + (2 * (data (entries r.s)).length + 1) +
        (2 * (data (rhs r.s)).length + 1) + (ResidualPath.encode r.path).length +
        (2 * r.ellipsoid.elim 0 List.length + 2) + tail.length := by
      simp only [xs, output, QueuePair.header, QueueBlocks.output, suffixOf,
        List.length_append, SystemFrames.frame_length, natural_length, ResidualFrame.length]
      omega
    have up (d : ℕ) (hd : d ≤ xs.length) :
        d * ReducedInput.limit.eval d ≤ xs.length * ReducedInput.limit.eval xs.length :=
      Nat.mul_le_mul hd (evalMono _ hd)
    have h₁ := bv.trans (up _ (by omega))
    have h₂ := bw.trans (up _ (by omega))
    simp only [budget, eval_add, eval_mul, eval_ofNat, eval_X]
    omega

def answer {k : ℕ} (ys : Bits) : List (Residual k) → Option (Bits × Residual k × Bits)
  | [] => none
  | r :: rs => some (ys, r, ResidualStorage.encode rs)

/-- On every typed queue the machine output decodes to the head and the
untouched encoded remainder. The two counters distinguish program steps
from the following reader traces. -/
theorem roundtrip (k : ℕ) :
    let ticks := (QueueLimit.limit k).bits
    ∃ (p : Polynomial ℕ) (ys : Bits), CounterBits.value ys + 1 = QueueLimit.limit k ∧
      ys.length = ticks.length ∧ ∀ rs : List (Residual k),
        let xs := ResidualStorage.encode rs
        ∃ out t u, run (QueueGate.machine k).code xs (p.eval xs.length) = some (out, t) ∧
          read k ticks out = some (answer ys rs, u) ∧
          t + u ≤ (p + budget.comp p).eval xs.length := by
  intro ticks
  obtain ⟨p, ys, hv, hw, hg⟩ := QueueGate.execution k
  refine ⟨p, ys, hv, hw, ?_⟩
  intro rs xs
  obtain ⟨t, ht, ho, hb⟩ := hg rs
  have hu : ∃ u, read k ticks (QueueGate.view ys rs) = some (answer ys rs, u) ∧
      u ≤ budget.eval (QueueGate.view ys rs).length := by
    cases rs with
    | nil =>
      refine ⟨5, empty k ticks, ?_⟩
      change 5 ≤ budget.eval 3
      simp only [budget, eval_add, eval_mul, eval_X, eval_ofNat]
      omega
    | cons r rs => exact recover hw r (ResidualStorage.encode rs)
  obtain ⟨u, hr, bu⟩ := hu
  refine ⟨_, t, u, ht, hr, ?_⟩
  rw [eval_add, eval_comp]
  exact Nat.add_le_add hb (bu.trans (evalMono _ (ho.le.trans hb)))

/-- The clock is specialized in the program. Only executed instructions
and the subsequent reader traces are added to the returned subtotal. -/
def resume (k : ℕ) (ticks xs : Bits) := do
  let a := QueueGate.guardQueue (reader ticks k)
  let (z, t) ← run a.code xs (a.fuel xs.length)
  let (head, u) ← read k ticks z
  return (head, t + u)

theorem finish (k : ℕ) (ticks : Bits) : resume k ticks [] = some (none, 10) := by
  simp only [resume, List.length_nil, QueueGate.empty, Option.bind_eq_bind, Option.bind_some, empty]
  rfl

theorem pending {k : ℕ} {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d))
    (r : Residual k) (tail : Bits) :
    let xs := ResidualStorage.record r ++ tail
    let f := (QueueGate.guardQueue (reader ticks k)).fuel xs.length
    ∃ t, resume k ticks xs = some (some (ys, r, tail), t) ∧ t ≤ f + budget.eval f := by
  intro xs f
  obtain ⟨t, ht, ho, hb⟩ := BitRoutine.measured (record hd r tail)
  have hg := QueueGate.restore (a := reader ticks k) (ResidualStorage.nonempty r tail) ht
  have he := run_mono hg (show (reader ticks k).fuel xs.length + 2 ≤ f from
    Nat.add_le_add (le_refl _) (by decide : 2 ≤ 5))
  obtain ⟨u, hu, bu⟩ := recover (BorrowCost.single hd).1 r tail
  refine ⟨t + 2 + u, ?_, ?_⟩
  · unfold resume
    change (run _ _ f).bind _ = _
    rw [he]
    simp only [Option.bind_some, Option.bind_eq_bind, hu]
    rfl
  · have h : t + 2 ≤ f := Nat.add_le_add hb (by decide : 2 ≤ 5)
    exact Nat.add_le_add h (bu.trans (evalMono _ (ho.le.trans
      ((Nat.le_add_right t 2).trans h))))

/-- Every successful entry in the recursive queue has the same decoded
result under the framed reader. One polynomial covers all clocks of a fixed
width, including leading zeros after earlier debits. -/
theorem compatible (k w : ℕ) :
    ∃ p : Polynomial ℕ, ∀ (ticks : Bits), ticks.length = w → ∀ (rs : List (Residual k)) head g,
      QueueEntry.read k ticks (ResidualStorage.encode rs) = some (head, g) →
      ∃ t, resume k ticks (ResidualStorage.encode rs) = some (head, t) ∧
        t ≤ p.eval (ResidualStorage.encode rs).length := by
  obtain ⟨p, hp⟩ := (QueueGate.guardQueue (reader (List.replicate w false) k)).polynomial
  refine ⟨p + budget.comp p + 10, ?_⟩
  intro ticks hw rs head g old
  rw [eval_add, eval_add, eval_comp, eval_ofNat, hp]
  cases rs with
  | nil =>
    change QueueEntry.read k ticks [] = _ at old
    rw [QueueEntry.empty] at old
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj old)
    exact ⟨10, finish _ _, Nat.le_add_left _ _⟩
  | cons r rs =>
    let tail := ResidualStorage.encode rs
    change QueueEntry.read k ticks (ResidualStorage.record r ++ tail) = _ at old
    have live := old
    rw [QueueEntry.live _ _ _ (ResidualStorage.nonempty _ _)] at live
    obtain ⟨⟨ys, d⟩, hd, _⟩ := Option.bind_eq_some_iff.mp live
    obtain ⟨g', _, h⟩ := QueueEntry.first r ticks ys hd
    rw [h tail] at old
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj old)
    obtain ⟨t, ht, hb⟩ := pending hd r tail
    refine ⟨t, ht, le_trans ?_ (Nat.le_add_right _ _)⟩
    have hf : (QueueGate.guardQueue (reader ticks k)).fuel =
        (QueueGate.guardQueue (reader (List.replicate w false) k)).fuel := by
      simp only [QueueGate.guardQueue, reader, BitRoutine.seq, QueueHeader.routine,
        hw, List.length_replicate]
    rw [hf] at hb
    exact hb

end FlatnessBits.QueueUnpack
