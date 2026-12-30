/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerFinishLog

namespace FlatnessBits.LayerTally
open BranchTape LiftPath LayerOutgoing LayerTrail LayerTrace LayerStartTrace LayerSummary
open LayerInvoice LayerBatches LayerFinishLog LayerForest LayerDeterminism
open ResidualStorage (encode)
variable {k : ℕ} {rs zs : Queue k} {xs : List (Entry k)} {ps : List Parts}
  {as : List Pass} {bs : Bits} {v : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

def visits (xs : List (Entry k)) (ps : List Parts) (as : List Pass) :=
  19 * xs.length + (xs.map Entry.read).sum + 2 * (xs.map Entry.volume).sum +
    2 * (ps.map Parts.input).sum + (ps.map Parts.ellipsoid).sum +
    2 * (ps.map Parts.output).sum + (ps.map Parts.parse).sum +
    (ps.map Parts.project).sum + (as.map Pass.write).sum + (as.map Pass.scan).sum

theorem charges (h : Batches rs xs zs ps as) :
    total xs ps = visits xs ps as ∧
    27 * xs.length + 2 * (xs.map Entry.volume).sum +
      2 * (ps.map Parts.input).sum + 2 * (ps.map Parts.output).sum +
      4 * (as.map Pass.volume).sum ≤ visits xs ps as := by
  obtain ⟨he, hb⟩ := LayerBatches.cost h
  simp only [visits, total]
  omega

inductive Tally (k : ℕ) where
  | seedHit (scan : ℕ)
  | loop (scan : ℕ) (ps : List Parts) (passes : List Pass) (exit : Exit k)

def Tally.time (rs : Queue k) (xs : List (Entry k)) (bs : Bits) : Tally k → ℕ
  | .seedHit c => initial rs + (c + 1) + 2 + (2 * bs.length + 3)
  | .loop c ps as e => initial rs + (c + 1) + 2 + (visits xs ps as + e.time bs)

def Tally.volume (rs : Queue k) (xs : List (Entry k)) : Tally k → ℕ
  | .seedHit _ => (encode rs).length
  | .loop _ ps as e => (encode rs).length + (xs.map Entry.volume).sum +
    (ps.map Parts.input).sum + (ps.map Parts.output).sum +
    2 * (as.map Pass.volume).sum + e.volume

inductive Real : Queue k → List (Entry k) → Bits → Tally k → Prop
  | seedHit {rs : Queue k} {bs : Bits} {c : ℕ}
      (he : ReturnControl.seed rs = some (.inl bs, initial rs + (c + 1)))
      (hs : LayerReadout.Scan rs bs c) : Real rs [] bs (.seedHit c)
  | loop {rs zs : Queue k} {xs : List (Entry k)} {ps : List Parts} {as : List Pass}
      {bs : Bits} {c v : ℕ} {e : Exit k}
      (he : ReturnControl.seed rs = some (.inr (encode rs), initial rs + (c + 1)))
      (hm : Miss k (encode rs) c)
      (hp : Trail rs xs zs) (hf : Stop zs bs v)
      (hr : Recorded rs xs zs ps) (hb : Batches rs xs zs ps as)
      (hl : Last zs bs e) : Real rs xs bs (.loop c ps as e)

theorem unique {a b : Tally k} (h : Real rs xs bs a) (g : Real rs xs bs b) : a = b := by
  cases h with
  | seedHit he hs =>
    cases g with
    | seedHit _ ht => rw [(LayerReadout.fixed hs ht).2]
    | loop hg _ _ _ _ _ _ => rw [he] at hg; cases hg
  | loop he hm hp hf hr hb hl =>
    cases g with
    | seedHit hg _ => rw [he] at hg; cases hg
    | loop _ hn hq hw hs hc hi =>
      obtain ⟨_, rfl, _, _⟩ := unique_trail hp hf hq hw
      obtain rfl := unique_record hr hs
      rw [(LayerFuel.unique hm.1 hn.1).2, LayerBatches.unique hb hc, LayerFinishLog.unique hl hi]

theorem extract (h : After rs xs bs v) (hs : Separate rs) (hr : ∀ r ∈ rs, r.ready) :
    ∃! a, Real rs xs bs a ∧ v = Tally.time rs xs bs a := by
  suffices ∃ a, Real rs xs bs a ∧ v = Tally.time rs xs bs a by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha, fun b hb ↦ unique hb.1 ha.1⟩
  cases h with
  | leaf he _ =>
    obtain ⟨c, hc, rfl⟩ := LayerReadout.seed rs hs hr he
    exact ⟨_, .seedHit he hc, rfl⟩
  | queued he hl hp hf =>
    obtain ⟨c, hc, rfl⟩ := LayerOutgoing.seed rs he
    obtain ⟨ps, hd, _, ht⟩ := expanded hp
    obtain ⟨as, hb, _⟩ := recover hd
    obtain ⟨e, ⟨hi, hv⟩, _⟩ := LayerFinishLog.last hf (LayerTrail.stable hp hl hs).1.2.1
    refine ⟨_, .loop he hc hp hf hd hb hi, ?_⟩
    rw [ht, (charges hb).1, hv]; rfl

theorem volume {a : Tally k} (h : Real rs xs bs a) :
    2 * a.volume rs xs + 27 * xs.length + 12 ≤ a.time rs xs bs := by
  have hh := seed_size rs
  cases h with
  | seedHit _ hs =>
    have hi := hs.2.1
    simp only [Tally.volume, Tally.time, List.length_nil]
    omega
  | loop _ _ _ _ _ hb hi =>
    have hc := (charges hb).2
    have hf := LayerFinishLog.space hi
    simp only [Tally.volume, Tally.time]
    omega

end FlatnessBits.LayerTally
