/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerTally

namespace FlatnessBits.LayerReceipt
open BranchTape LiftPath LayerTrail LayerTrace LayerStartTrace LayerSummary LayerForest
open LayerTally LayerDeterminism
variable {k : ℕ} {rs : Queue k} {xs : List (Entry k)} {bs : Bits} {a : Tally k}
local instance : ReturnControl.Driver := LayerFeed.driver

theorem replay (h : Real rs xs bs a) (hs : Separate rs) (hr : ∀ r ∈ rs, r.ready) :
    After rs xs bs (a.time rs xs bs) := by
  cases h with
  | seedHit he _ => exact .leaf he (scan _ hr he)
  | loop he _ hp hf hd hb hi =>
    have hl : live rs := (show _ ∧ live rs from scan _ hr he).2
    obtain ⟨_, hg, _, ht⟩ := expanded hp
    obtain rfl := unique_record hg hd
    obtain ⟨_, ⟨hg', hw⟩, _⟩ := LayerFinishLog.last hf (LayerTrail.stable hp hl hs).1.2.1
    obtain rfl := LayerFinishLog.unique hg' hi
    have hh := After.queued he hl hp hf
    rw [ht, (charges hb).1, hw] at hh
    exact hh

theorem agreement {ys : List (Entry k)} {cs : Bits} {b : Tally k}
    (h : Real rs xs bs a) (g : Real rs ys cs b)
    (hs : Separate rs) (hr : ∀ r ∈ rs, r.ready) :
    xs = ys ∧ bs = cs ∧ a = b := by
  obtain ⟨rfl, rfl, _⟩ := unique_after (replay h hs hr) (replay g hs hr)
  exact ⟨rfl, rfl, LayerTally.unique h g⟩

structure Receipt (k : ℕ) where
  first : Answer k
  descent : ℕ
  steps : List (Entry k)
  tally : Tally k

def Receipt.time (s : SystemReader.Input) (bs : Bits) (r : Receipt k) :=
  MarkerHeader.cost s + (r.descent + r.tally.time r.first.toList r.steps bs)

def Receipt.volume (r : Receipt k) := r.tally.volume r.first.toList r.steps

variable {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)

def Correct (bs : Bits) (r : Receipt k) :=
  DirectInitial.initial A b (system A b) rfl = some (r.first, r.descent) ∧
    Real r.first.toList r.steps bs r.tally

theorem certified : ∃ z t r,
    LayerSearch.solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, t) ∧
    TapeEnd.valid A b z ∧ Correct A b (TapeReplay.encode z) r ∧
    t = r.time ⟨m, k, A, b⟩ (TapeReplay.encode z) ∧
    ∀ cs q, Correct A b cs q → cs = TapeReplay.encode z ∧ q = r := by
  obtain ⟨_, hf⟩ := LayerArchive.certified k
  obtain ⟨d, i, z, t, xs, j, hd, ht, hz, hv, he, _, _, hm, _⟩ := hf A b
  obtain ⟨hs, _, hr⟩ := hm d.toList List.mem_cons_self
  obtain ⟨a, ⟨ha, rfl⟩, _⟩ := LayerTally.extract hv hs hr
  refine ⟨z, t, ⟨d, i, xs, a⟩, ht, hz, ⟨hd, ha⟩, he, ?_⟩
  rintro cs ⟨e, l, ys, q⟩ ⟨hi, hq⟩
  dsimp only at hi hq
  rw [hd] at hi
  cases hi
  obtain ⟨rfl, rfl, rfl⟩ := agreement hq ha hs hr
  exact ⟨rfl, rfl⟩

theorem exact_time (cs : Bits) (t : ℕ) :
    LayerSearch.solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (cs, t) ↔
      ∃! r, Correct A b cs r ∧ t = r.time ⟨m, k, A, b⟩ cs := by
  obtain ⟨_, _, r, ht, _, hc, he, hu⟩ := certified A b
  constructor
  · intro h
    rw [ht] at h
    cases h
    exact ⟨r, ⟨hc, he⟩, fun q hq ↦ (hu _ q hq.1).2⟩
  · rintro ⟨q, ⟨hq, hw⟩, _⟩
    obtain ⟨rfl, rfl⟩ := hu _ q hq
    rw [ht, hw, he]

/-- The same polynomial that bounds the measured subtotal also pays
for the indicated tape volumes with their actual multiplicities. -/
theorem bound (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) (cs : Bits) (r : Receipt k),
    Correct A b cs r →
      let s : SystemReader.Input := ⟨m, k, A, b⟩
      MarkerHeader.cost s + r.descent + 2 * r.volume + 27 * r.steps.length + 12 ≤ r.time s cs ∧
      r.time s cs + cs.length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f, hf⟩ := LayerSearch.certified k
  refine ⟨f, ?_⟩
  intro m A b cs r h s
  obtain ⟨_, _, _, ht, _, _, _, _, hu⟩ := hf A b
  obtain ⟨_, _, _, hw, _, _, he, hi⟩ := certified A b
  rw [ht] at hw
  obtain ⟨hb, hp⟩ := Prod.mk.inj (Option.some.inj hw)
  rw [hb, hp] at hu
  obtain ⟨rfl, rfl⟩ := hi _ r h
  refine ⟨?_, ?_⟩
  · have ha := LayerTally.volume h.2
    dsimp only [Receipt.time, Receipt.volume]
    omega
  · rw [he] at hu
    exact hu

end FlatnessBits.LayerReceipt
