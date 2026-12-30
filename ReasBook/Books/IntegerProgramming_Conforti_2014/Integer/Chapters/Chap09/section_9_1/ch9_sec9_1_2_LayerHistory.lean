/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerTranscript

/-! Recovery through every queue visited by the solver. The region
is the one after initial reduction. For unbounded inputs it can be
a proper subset of the original set of integer points. -/
namespace FlatnessBits.LayerHistory
open BranchTape LayerTrail LayerCheckpoint LayerTranscript LayerStartTrace Polynomial
open FrontierFinish (region)
variable {k : ℕ}

def Replay (qs : List (Queue k)) (z : Fin k → ℤ) (t b : ℕ) (x : Input qs) :=
  Matches z qs x ∧
    (LayerCheckpoint.run qs x).1 = List.replicate qs.length (TapeReplay.encode (some z)) ∧
    t + (LayerCheckpoint.run qs x).2 + lengths qs x +
      qs.length * EncodingSize.integerVector z ≤ b

theorem combined (k : ℕ) : ∃ p : Polynomial ℕ, ∀ (rs : Queue k) (xs : List (Entry k))
    (t b : ℕ), Common (region rs) (history rs xs) →
    t + (history rs xs).length + ((history rs xs).map storage).sum ≤ b →
    ∀ z, z ∈ region rs ↔ ∃! x, Replay (history rs xs) z t (p.eval b) x := by
  obtain ⟨f, hf⟩ := measured_all k
  refine ⟨X + X * f, ?_⟩
  intro rs xs t b h hb z
  constructor
  · intro hz
    obtain ⟨x, hx, hu⟩ := sources h z hz
    obtain ⟨ho, hv⟩ := hf _ _ h b (by omega) z x hx
    refine ⟨x, ⟨hx, ho, ?_⟩, fun y hy ↦ hu y hy.1⟩
    simp only [eval_add, eval_mul, eval_X]
    have hh := hv.trans (Nat.mul_le_mul_right (f.eval b)
      (show (history rs xs).length ≤ b by omega))
    omega
  · rintro ⟨x, ⟨hx, _⟩, _⟩
    change LayerSource.Source rs × Input (xs.map Entry.queue) at x
    obtain ⟨q, y⟩ := x
    have hm : LayerSource.replay rs z q := hx.1
    exact (LayerSource.exists_iff rs z).mp ⟨q, (LayerSource.replay_iff _ _ _).mp hm⟩

/-- No direction, external reduction or success hypotheses. The same
polynomial bounds the measured solver plus the volume of the queues
and, separately, the solver plus replays for a single retained point. -/
theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    let s : SystemReader.Input := ⟨m, k, A, b⟩
    let bound := f.eval (rational_linear_system_encoding_size A b)
    ∃ a u z t xs v,
      DirectInitial.initial A b (system A b) rfl = some (a, u) ∧
      LayerSearch.solve k (system A b) ⟨s, rfl, le_rfl⟩ = some (TapeReplay.encode z, t) ∧
      TapeEnd.valid A b z ∧
      After a.toList xs (TapeReplay.encode z) v ∧ t = MarkerHeader.cost s + (u + v) ∧
      PendingBranch.Covers A b a.toList ∧
      (match z with | none => region a.toList = ∅ | some y => y ∈ region a.toList) ∧
      let qs := history a.toList xs
      Common (region a.toList) qs ∧
      t + qs.length + (qs.map storage).sum ≤ bound ∧
      ∀ y, y ∈ region a.toList ↔ ∃! x, Replay qs y t bound x := by
  obtain ⟨p, hp⟩ := LayerInitial.certified k
  obtain ⟨q, hq⟩ := LayerSearch.certified k
  obtain ⟨f, hf⟩ := combined k
  let g := p + q + q
  refine ⟨g + f.comp g, ?_⟩
  intro m A b s bound
  let l := rational_linear_system_encoding_size A b
  obtain ⟨a, u, hu, hr, hs, hb⟩ := hp A b
  obtain ⟨z, t, _, ht, _, hz, _, _, hw⟩ := hq A b
  obtain ⟨xs, v, hv, he⟩ := LayerStartTrace.start s a u hu hs ht
  obtain ⟨hc, ha, _⟩ := WireStart.covers A b a hr
  have hm := (sound hv hs ha).1
  have hl := space hv hs ha
  have hg : t + (history a.toList xs).length + ((history a.toList xs).map storage).sum ≤
      g.eval l := by
    simp only [g, l, eval_add]
    omega
  have eq : bound = g.eval l + f.eval (g.eval l) := by
    simp only [bound, l, eval_add, eval_comp]
  refine ⟨a, u, z, t, xs, v, hu, ht, hz, hv, he, hc, (by have ho := outcome hv hs ha; cases z <;> exact ho), hm,
    hg.trans (by rw [eq]; omega), ?_⟩
  intro y
  have hh := hf _ _ _ _ hm hg y
  constructor
  · intro hy
    obtain ⟨x, hx, _⟩ := hh.mp hy
    obtain ⟨w, hw', hw''⟩ := sources hm y hy
    exact ⟨x, ⟨hx.1, hx.2.1, hx.2.2.trans (by rw [eq]; omega)⟩,
      fun j hj ↦ (hw'' j hj.1).trans (hw'' x hx.1).symm⟩
  · rintro ⟨x, hx, _⟩
    have hi : LayerSource.replay a.toList y x.1 := hx.1.1
    exact (LayerSource.exists_iff _ _).mp ⟨_, (LayerSource.replay_iff _ _ _).mp hi⟩

end FlatnessBits.LayerHistory
