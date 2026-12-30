/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireStart

namespace FlatnessBits.QueueTraffic
open MarkerQueue (Packet packet)
open BatchLoop LiftPath BranchTape Retained
variable {k : ℕ}

def width : BatchLoop.Action k → ℕ
  | .found bs => bs.length
  | .next q => q.val.length

theorem pushed (xs ys : Bits) :
    (WireJoin.push xs ys).1.length < (WireJoin.push xs ys).2 := by
  rw [WireJoin.push_eq,QueueOutput.pushed]
  simp only [List.length_append]
  omega

theorem step_paid (p : Packet k) (hn : p.val ≠ []) {a : Action k} {t : ℕ}
    (h : step p hn = some (a,t)) : width a < t := by
  rw [step] at h
  split at h
  · contradiction
  · rename_i r raw tail i e
    dsimp only at h
    split at h
    · contradiction
    · rename_i z v he
      cases h
      exact (BatchVisit.short r _ _ he).trans_le (Nat.le_add_left _ _)
    · rename_i ts v he
      cases h
      exact (pushed ts tail).trans_le (Nat.le_add_left _ _)

theorem tick_paid (p : Packet k) {a : Action k} {t : ℕ}
    (h : tick p = some (some a,t)) : width a + 5 ≤ t := by
  by_cases hn : p.val = []
  · rw [BatchLoop.empty p hn] at h;cases h
  rw [busy p hn] at h
  obtain ⟨⟨y,v⟩,hy,he⟩ := Option.map_eq_some_iff.mp h
  cases he
  change width y+5 ≤ 4+v
  have := step_paid p hn hy
  omega

/-- Each update records the number of newly written packet bits. The
last event records the returned answer, including the rejection tag. -/
inductive History : Packet k → Bits → ℕ → List ℕ → Prop
  | empty (p : Packet k) (h : p.val = []) : History p [true] 6 [1]
  | found (p : Packet k) (bs : Bits) (t : ℕ) (h : tick p = some (some (.found bs),t)) :
      History p bs t [bs.length]
  | next (p q : Packet k) (bs : Bits) (u t : ℕ) (ls : List ℕ)
      (h : tick p = some (some (.next q),u)) (rest : History q bs t ls) :
      History p bs (u+t) (q.val.length :: ls)

theorem paid {p : Packet k} {bs : Bits} {t : ℕ} {ls : List ℕ} (h : History p bs t ls) :
    ls.sum+5*ls.length ≤ t := by
  induction h with
  | empty => decide
  | found p bs t he =>
    simpa [width] using tick_paid p he
  | next p q bs u t ls he _ ih =>
    have g := tick_paid p he
    rw [width] at g
    rw [List.sum_cons,List.length_cons]
    omega

theorem trace (p : Packet k) (bs : Bits) (t : ℕ) (h : loop p = some (bs,t)) :
    ∃ ls, History p bs t ls := by
  by_cases hn : p.val = []
  · rw [done _ hn] at h;cases h;exact ⟨_,.empty _ hn⟩
  rw [loop] at h
  split at h
  · contradiction
  · rename_i v hv
    rw [busy p hn] at hv
    obtain ⟨⟨a,w⟩,_,he⟩ := Option.map_eq_some_iff.mp hv
    cases he
  · rename_i z u he
    cases h
    exact ⟨_,.found p _ _ he⟩
  · rename_i q u he
    obtain ⟨⟨a,v⟩,ha,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    obtain ⟨ls,hl⟩ := trace q _ v ha
    exact ⟨_,.next p q _ u v ls he hl⟩
termination_by LiveGuard.measure p
decreasing_by exact descends (by assumption)

end FlatnessBits.QueueTraffic

namespace FlatnessBits.QueueTraffic
open BranchTape QueuePolynomial FrontierWeight Polynomial
open MarkerQueue (Packet packet)
open BatchLoop
variable {k : ℕ}

theorem count {p : Packet k} {bs : Bits} {t : ℕ} {ls : List ℕ} (h : History p bs t ls) :
    ls.length ≤ LiveGuard.measure p+1 := by
  induction h with
  | empty | found => simp
  | next p q bs u t ls he _ ih =>
    have := descends he
    rw [List.length_cons]
    omega

theorem total_written (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    (rs : Queue k), ∀ hl : live rs, PendingBranch.Covers A b rs →
    ∃ z t ls, loop (packet rs hl) = some (TapeReplay.encode z,t) ∧
      TapeEnd.valid A b z ∧ History (packet rs hl) (TapeReplay.encode z) t ls ∧
      ls.length ≤ total rs+1 ∧ ls.sum+5*ls.length ≤ t ∧
      t + TapeEnd.output z ≤ 6+(iter p (total rs)).eval (storage rs) := by
  obtain ⟨p,hp⟩ := direct_bound k
  refine ⟨p,?_⟩
  intro m A b rs hl hc
  obtain ⟨z,t,ht,hz,_,hb⟩ := hp A b rs hl hc
  obtain ⟨ls,hh⟩ := trace _ _ _ ht
  have hn := count hh
  rw [LiveGuard.measured] at hn
  exact ⟨z,t,ls,ht,hz,hh,hn,paid hh,hb⟩

end FlatnessBits.QueueTraffic

namespace FlatnessBits.QueueTraffic
open LiftPath BranchTape SystemReader FrontierWeight Polynomial
variable {k : ℕ}

/-- The initial batch either writes a point or hands its entire encoding
to the queue loop. Both forms include the final answer exactly once. -/
inductive Issued (rs : Queue k) : Bits → ℕ → List ℕ → Prop
  | found (bs : Bits) (t : ℕ) (he : PackedLeaf.batch rs = some (.inl bs,t)) :
      Issued rs bs t [bs.length]
  | queued (bs : Bits) (t u : ℕ) (ls : List ℕ) (hl : live rs)
      (he : PackedLeaf.batch rs = some (.inr (ResidualStorage.encode rs),t))
      (hh : History (MarkerQueue.packet rs hl) bs u ls) :
      Issued rs bs (t+u) ((ResidualStorage.encode rs).length :: ls)

theorem issued {rs : Queue k} {y : Sum Bits Bits} {t u : ℕ} {bs : Bits}
    (he : PackedLeaf.batch rs = some (y,t)) (h : WireStart.Good k y)
    (hn : WireStart.next k t y h = some (bs,u)) : ∃ ls, Issued rs bs u ls := by
  obtain ⟨z,_,i,_,hi,_⟩ := PackedLeaf.certified rs
  rw [hi] at he
  cases he
  cases z with
  | some x =>
    cases hn
    exact ⟨_,.found _ _ hi⟩
  | none =>
    change MarkerQueue.Live k (ResidualStorage.encode rs) at h
    have hl : live rs := by
      obtain ⟨ts,e,ht⟩ := h
      rwa [ResidualStorage.injective k e]
    change ((BatchLoop.loop (MarkerQueue.packet rs hl)).map fun a ↦ (a.1,t+a.2)) = _ at hn
    obtain ⟨⟨a,v⟩,hv,ha⟩ := Option.map_eq_some_iff.mp hn
    cases ha
    obtain ⟨ls,hh⟩ := trace _ _ _ hv
    exact ⟨_,.queued _ _ _ ls hl hi hh⟩

theorem ledger {rs : Queue k} {bs : Bits} {u : ℕ} {ls : List ℕ} (h : Issued rs bs u ls) :
    ls.length ≤ total rs+2 ∧ ls.sum+ls.length ≤ u := by
  cases h with
  | found _ he =>
    have h := PackedLeaf.batch_paid _ he
    simp [PackedLeaf.volume] at h
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  | queued t v xs hl he hh =>
    have h : (ResidualStorage.encode rs).length < t := PackedLeaf.batch_paid _ he
    have h1 := count hh
    rw [LiveGuard.measured] at h1
    have h2 := paid hh
    rw [List.length_cons,List.sum_cons]
    omega

theorem input_to_output (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z a t u ls,
    DirectInitial.initial A b (system A b) rfl = some (a,t) ∧
    Issued a.toList (TapeReplay.encode z) u ls ∧
    WireStart.run k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ =
      some (TapeReplay.encode z,MarkerHeader.cost ⟨m,k,A,b⟩+(t+u)) ∧
    TapeEnd.valid A b z ∧ ls.length ≤ weight k + 2 ∧
    (system A b).length + ls.sum + ls.length < MarkerHeader.cost ⟨m,k,A,b⟩+(t+u) ∧
    MarkerHeader.cost ⟨m,k,A,b⟩+(t+u) ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := WireStart.descent k
  obtain ⟨q,hq⟩ := WireStart.process k
  refine ⟨p+q.comp p,?_⟩
  intro m A b
  let s : Input := ⟨m,k,A,b⟩
  obtain ⟨a,t,ht,hs,hb⟩ := hp A b
  obtain ⟨y,v,hv,h,z,u,hu,ha,_,hc⟩ := hq A b a hs
  obtain ⟨ls,hls⟩ := issued hv h hu
  obtain ⟨hl,hg⟩ := ledger hls
  have hw := (WireStart.covers A b a hs).2.2
  refine ⟨z,a,t,u,ls,ht,hls,WireStart.written s le_rfl ht hv h hu,ha,by omega,?_,?_⟩
  · have hi : (system A b).length < MarkerHeader.cost ⟨m,k,A,b⟩ := PackedLeaf.system_paid s
    omega
  · have he := hc.trans (evalMono q ((Nat.le_add_left _ _).trans hb))
    rw [eval_add,eval_comp]
    omega

end FlatnessBits.QueueTraffic
