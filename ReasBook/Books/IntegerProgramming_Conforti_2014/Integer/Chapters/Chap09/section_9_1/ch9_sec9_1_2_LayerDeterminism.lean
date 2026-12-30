/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerSummary

/-! The event list, including all intermediate queues and its individual
read and visit times, is forced by the actual computation. -/
namespace FlatnessBits.LayerDeterminism
open BranchTape LayerTrail LayerTrace LayerStartTrace
variable {k : ℕ} {rs zs us : Queue k} {xs ys : List (Entry k)}
  {a b : Bits} {u v : ℕ}

theorem unique_stop (h : Stop rs a u) (g : Stop rs b v) : a = b ∧ u = v := by
  cases h with
  | empty => cases g; exact ⟨rfl, rfl⟩
  | found _ ha =>
    cases g with
    | found _ hb =>
      rw [ha] at hb
      cases hb
      exact ⟨rfl, rfl⟩

theorem no_successor (h : Stop rs a u) (g : Trail rs xs zs) : xs = [] ∧ rs = zs := by
  cases g with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ hv _ _ =>
    cases h with
    | found _ hf => rw [hv] at hf; cases hf

theorem unique_trail (h : Trail rs xs zs) (ha : Stop zs a u)
    (g : Trail rs ys us) (hb : Stop us b v) :
    xs = ys ∧ zs = us ∧ a = b ∧ u = v := by
  induction h generalizing ys us with
  | nil =>
    obtain ⟨rfl, rfl⟩ := no_successor ha g
    exact ⟨rfl, rfl, unique_stop ha hb⟩
  | cons hl hx ex hp ih =>
    cases g with
    | nil =>
      cases hb with
      | found _ hf => rw [hx] at hf; cases hf
    | cons _ hy ey hq =>
      rw [hx] at hy
      cases hy
      have eq := ResidualStorage.injective k (ex.symm.trans ey)
      cases eq
      obtain ⟨rfl, hw⟩ := ih ha hq hb
      exact ⟨rfl, hw⟩

theorem unique_after (h : After rs xs a u) (g : After rs ys b v) :
    xs = ys ∧ a = b ∧ u = v := by
  cases h with
  | leaf he _ =>
    cases g with
    | queued hg _ _ _ => rw [he] at hg; cases hg
    | leaf hg _ =>
      rw [he] at hg
      cases hg
      exact ⟨rfl, rfl, rfl⟩
  | queued he _ hp hf =>
    cases g with
    | leaf hg _ => rw [he] at hg; cases hg
    | queued hg _ hq hw =>
      rw [he] at hg
      cases hg
      obtain ⟨rfl, _, rfl, rfl⟩ := unique_trail hp hf hq hw
      exact ⟨rfl, rfl, rfl⟩

open LayerSummary LayerInvoice

theorem unique_parts {r : LiftPath.Residual k} {p q : Parts}
    (h : Details r rs a p) (g : Details r rs b q) : p = q ∧ a = b := by
  obtain ⟨i, w, o, c, d, l⟩ := p
  obtain ⟨i', w', o', c', d', l'⟩ := q
  obtain ⟨x, as', vs, ha, hi, ho, ⟨_, hw⟩, hc, hd, _, hl⟩ := h
  obtain ⟨y, bs', ws, hb, hi', ho', ⟨_, hw'⟩, hc', hd', _, hl'⟩ := g
  have e := Option.some.inj (ha.symm.trans hb)
  subst bs'
  obtain ⟨ex, ew⟩ := Prod.mk.inj (Option.some.inj (hw.symm.trans hw'))
  have ey : x = y := Subtype.ext (vector_injective (List.cons.inj ex).2)
  subst y
  have ec := (Prod.mk.inj (Option.some.inj (hc.symm.trans hc'))).2
  obtain ⟨ev, ed⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hd'))
  subst ws
  obtain ⟨ea, el⟩ := Prod.mk.inj (Option.some.inj (hl.symm.trans hl'))
  have ei := hi.symm.trans hi'
  have eo := ho.symm.trans ho'
  dsimp only at ei eo ew ec ed el
  cases ei; cases eo; cases ew; cases ec; cases ed; cases el
  exact ⟨rfl, Sum.inr.inj ea⟩

theorem unique_record {ps qs : List Parts}
    (h : Recorded rs xs zs ps) (g : Recorded rs xs zs qs) : ps = qs := by
  induction h generalizing qs with
  | done => cases g; rfl
  | next _ _ _ hd _ _ ih =>
    cases g with
    | next _ _ _ hg _ hq =>
      rw [(unique_parts hd hg).1, ih hq]

theorem exact_total (h : Trail rs xs zs) :
    ∃! ps, Recorded rs xs zs ps ∧ ps.length = xs.length ∧ bill xs = total xs ps := by
  obtain ⟨ps, hp, hm, hb⟩ := expanded h
  exact ⟨ps, ⟨hp, hm, hb⟩, fun qs hq ↦ unique_record hq.1 hp⟩

/-- The concrete input has one initial result. Its subsequent queue
record is unique, and every such record recovers the actual answer and
cost. In particular a different budget cannot be substituted. -/
theorem realized {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (d : Fin m → ℚ)
    (bs : Bits) (t : ℕ) :
    LayerSearch.solve k (system A d) ⟨⟨m, k, A, d⟩, rfl, le_rfl⟩ = some (bs, t) ↔
      ∃! xs, ∃ r i j, DirectInitial.initial A d (system A d) rfl = some (r, i) ∧
        After r.toList xs bs j ∧ t = MarkerHeader.cost ⟨m, k, A, d⟩ + (i + j) := by
  obtain ⟨_, hf⟩ := LayerArchive.certified k
  obtain ⟨r, i, z, w, xs, j, hi, hw, _, hx, he, _⟩ := hf A d
  constructor
  · intro h
    rw [hw] at h
    cases h
    refine ⟨xs, ⟨r, i, j, hi, hx, he⟩, ?_⟩
    rintro ys ⟨_, _, _, ha, hy, _⟩
    rw [hi] at ha
    cases ha
    exact (unique_after hy hx).1
  · rintro ⟨ys, ⟨_, _, l, ha, hy, ht⟩, _⟩
    rw [hi] at ha
    cases ha
    obtain ⟨_, hb, hl⟩ := unique_after hy hx
    rw [hw, hb, ht, hl, he]

end FlatnessBits.LayerDeterminism
