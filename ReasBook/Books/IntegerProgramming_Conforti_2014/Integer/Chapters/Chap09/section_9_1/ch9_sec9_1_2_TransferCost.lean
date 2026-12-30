/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TransferLoop

namespace FlatnessBits.TransferLoop
open ReturnControl (Driver)
open ReturnControl.Driver (amp basic super)
open FrameGate (Valid route code)
open FrameEntry (Steps state entry)
open StackExit (trace)
variable [Driver] {k : ℕ}

omit [Driver] in
theorem entered {b : Bool} {ys : Bits} {s : Config} {i : ℕ}
    (h : trace code i ⟨entry b, ys, [], []⟩ = some (s, i)) :
    trace code (i+1) ⟨0, b::ys, [], []⟩ = some (s, i+1) := by
  have e : trace code (i+1) ⟨0, b::ys, [], []⟩ =
      FrameGate.bump (trace code i ⟨entry b, ys, [], []⟩) := by cases b <;> rfl
  rw [e, h];rfl

theorem terminal (xs : Bits) (h : Valid k (false::xs)) :
    loop k (false::xs) h = some (xs, 2*xs.length+3) := by
  rw [loop]
  split <;> rename_i e <;> rw [FrameGate.done] at e <;> cases e
  rfl

omit [Driver] in
theorem exit_time {ys bs : Bits} {t n : ℕ} (h : Steps k false ys bs t n) :
    bs = ys ∧ t = 2*ys.length+2 := by
  have hv := FrameGate.terminal_ok k ys
  have e := FrameEntry.realize h hv
  have he : FrameEntry.gate false ys = (⟨8, [], [], ys.reverse++[]⟩, 2*ys.length+2) :=
    FrameEntry.returns (FrameGate.copy ys [])
  rw [FrameEntry.loop, dif_pos (by rw [he]), he] at e
  simp only [List.append_nil, List.reverse_reverse, Option.some.injEq, Prod.mk.injEq] at e
  exact ⟨e.1.symm, e.2.symm⟩

/-- The terminal copy occurs at most once. Earlier visits restore the
live queue by direct transfer, and their cost fits the old join charge. -/
theorem continuation {a : BatchLoop.Action k} {bs : Bits} {t n v : ℕ}
    (h : Steps k (state a).1 (state a).2 bs t n)
    (he : loop k (tape a) (FrameEntry.valid a) = some (bs, v)) (hb : v ≤ 5 * amp k t) :
    extra a + v ≤ 5 * amp k t := by
  cases a with
  | next p => exact (Nat.zero_add _).le.trans hb
  | found ys =>
    obtain ⟨hx, ht⟩ := exit_time (ys:=ys) h
    subst bs t
    change loop k (false::ys) (FrameGate.terminal_ok k ys) = some (ys, v) at he
    rw [terminal] at he
    have hw := (Prod.mk.inj (Option.some.inj he)).2
    have := basic k (2*ys.length+2)
    rw [extra]
    omega

theorem realize {t n : ℕ} {b : Bool} {ys bs : Bits}
    (hh : Steps k b ys bs t n) (h : Valid k (b::ys)) :
    ∃ v, loop k (b::ys) h = some (bs, v) ∧ bs.length < v ∧ v ≤ 5 * amp k t := by
  induction hh with
  | done b ys bs v he =>
    have hv : route (b::ys) = some (.inl bs, v+1) := by
      simp only [route, StackExit.agrees _ (entered he), Nat.zero_add, List.reverse_reverse]
    have hs := FrameEntry.writes (Steps.done (k := k) b ys bs v he)
    have := basic k v
    refine ⟨v+1, ?_, by omega, by omega⟩
    rw [loop]
    split <;> rename_i e <;> rw [hv] at e <;> cases e
    rfl
  | next b ys p hn a i u bs t n hr hs later ih =>
    have hi : 0 < i := (cost_bounds (StackExit.projects hr)).1
    have he : route (b::ys) = some (.inr p.val, i+1) := by
      simp only [route, StackExit.agrees _ (entered hr), Nat.zero_add]
    obtain ⟨j, hj, hb⟩ := reflects hs
    obtain ⟨v, hv, hl, hu⟩ := ih (FrameEntry.valid a)
    have hp := continuation later hv hu
    have hm := super k i u
    have hg := super k (i+u) t
    have := basic k i
    refine ⟨i+1+j+v, ?_, by omega, by omega⟩
    rw [loop]
    split <;> rename_i e <;> rw [he] at e <;> cases e
    split <;> rename_i e
    all_goals
      change step p hn = _ at e
      rw [hj] at e
      cases e
    rw [show loop k (tape a) _ = _ from hv]
    rfl

end FlatnessBits.TransferLoop

namespace FlatnessBits.TransferLoop
open ReturnControl (Driver seed seed_good seed_cost transfer)
open ReturnControl.Driver (amp basic super)
open SystemReader LiftPath BranchTape Polynomial
open FrameEntry (input initial shorten start_tag)
variable [Driver] {k : ℕ}

def resume (s : Input) (a : LiftPath.Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) : Option (Bits × ℕ) :=
  match he : seed a.toList with
  | none => none
  | some (y, t) =>
    let w := FrameGate.tag y
    (loop s.n w.1 (FrameGate.valid (seed_good s a ha he))).map fun z ↦ (z.1, t+w.2+z.2)

theorem begin_loop {y : Sum Bits Bits} (h : WireStart.Good k y) {bs : Bits} {v : ℕ}
    (hv : loop k ((input y).1::(input y).2) (initial h) = some (bs, v)) :
    loop k (FrameGate.tag y).1 (FrameGate.valid h) = some (bs, v) ∧ (FrameGate.tag y).2 = 2 := by
  cases y <;> exact ⟨hv, rfl⟩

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

/-- The comparison includes the first queue and every subsequent return.
Other operations inherit the instruction subtotals of FrameEntry. -/
theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w q,
    solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, w) ∧
    FrameEntry.solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, q) ∧
    TapeEnd.valid A b z ∧ (system A b).length + (TapeReplay.encode z).length < w ∧
    w ≤ 5 * amp k q+2 ∧ w + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f, hf⟩ := FrameGate.checked k
  obtain ⟨g, hg⟩ := ReturnControl.Driver.composition k f
  refine ⟨5*g+2, ?_⟩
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
  obtain ⟨w, hw', hl, hv'⟩ := realize hv (initial (seed_good s a ha hj))
  obtain ⟨hy, hy'⟩ := begin_loop (seed_good s a ha hj) hw'
  have hr : resume s a ha = some (TapeReplay.encode z, j+2+w) := by
    rw [resume]
    split <;> rename_i he <;> rw [hj] at he <;> cases he
    simp only [hy, hy', Option.map_some]
  have hp : (system A b).length < MarkerHeader.cost s := PackedLeaf.system_paid s
  change MarkerHeader.cost s + _ + _ ≤ _ at hb

  have hu' := super k u v
  have hd' := super k d (u+v)
  have hm' := super k (MarkerHeader.cost s) (d+(u+v))
  have hbasic := basic k d
  have hbase := basic k (MarkerHeader.cost s)
  let cost := MarkerHeader.cost s+(d+(u+v))
  have hc : MarkerHeader.cost s+(d+(j+2+w)) ≤ 5 * amp k cost+2 := by unfold cost;omega
  refine ⟨z, _, _, written s le_rfl hd hr, FrameEntry.written s le_rfl hd hold, hz, by omega, hc, ?_⟩
  simp only [eval_add, eval_mul, eval_ofNat, hg]
  have he := ReturnControl.increasing k (show cost+(TapeReplay.encode z).length ≤
      f.eval (rational_linear_system_encoding_size A b) by unfold cost; omega)
  have hh := super k cost (TapeReplay.encode z).length
  have hhl := basic k (TapeReplay.encode z).length
  omega

end FlatnessBits.TransferLoop
