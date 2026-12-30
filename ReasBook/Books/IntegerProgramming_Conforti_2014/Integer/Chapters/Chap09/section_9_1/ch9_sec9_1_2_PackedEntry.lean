/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PackedLoop

namespace FlatnessBits.PackedEntry
open SystemReader Polynomial LiftPath DescentResult BranchTape FrontierWeight QueuePolynomial
open MarkerSearch (initial Prepared start)
open DirectEntry (legal core)
variable {k : ℕ}

def resume (e : Result k) (h : Prepared e) : Option (Bits × ℕ) :=
  match e with
  | .infeasible => some (WireWriter.witness (n:=k) none)
  | .found z => some (WireWriter.witness (some z))
  | .pending r => do
    let (p,c) := initial r h
    let (a,u) ← PackedLoop.loop p
    return (a,c+u)

theorem process (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      (e : Result k), ∀ h : sound A b e,
    ∃ a t, resume e (start h) = some (TapeReplay.encode a,t) ∧ TapeEnd.valid A b a ∧
      (TapeReplay.encode a).length < t ∧ t ≤ f.eval (payload e) := by
  obtain ⟨p,hp⟩ := PackedLoop.direct_bound k
  let f := QueueOutput.budget k + iter p (weight k)
  refine ⟨SignedVectorWriter.budget.comp (2*X+1)+6+f.comp (X+1),?_⟩
  intro m A b e h
  rw [eval_add,eval_add,eval_ofNat,eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_one,
    eval_comp,eval_add (p:=X) (q:=1),eval_X,eval_one]
  cases e with
  | infeasible =>
    obtain ⟨t,ht,hl,hb⟩ := QueueWitness.written (n:=k) none
    refine ⟨none,t,?_,h,hl,?_⟩
    · rw [resume,WireWriter.witness_eq,ht]
    · rw [QueueWitness.length] at hb
      exact (hb.trans (Nat.le_add_right _ 6)).trans (Nat.le_add_right _ _)
  | found z =>
    obtain ⟨t,ht,hl,hb⟩ := QueueWitness.written (some z)
    refine ⟨some z,t,?_,h,hl,?_⟩
    · rw [resume,WireWriter.witness_eq,ht]
    · rw [QueueWitness.length] at hb
      exact (hb.trans (Nat.le_add_right _ 6)).trans (Nat.le_add_right _ _)
  | pending r =>
    have hl : live [r] := start h
    obtain ⟨a,u,hu,ha,hl',hb⟩ := hp A b [r] hl (PendingBranch.start A b h.2.2.1)
    let c := QueueOutput.debit [r] []
    refine ⟨a,c+u,?_,ha,hl'.trans_le (Nat.le_add_left _ _),?_⟩
    · simp only [resume,MarkerSearch.written,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def,c]
    · have hle : storage [r] ≤ r.costSize + 1 := by
        rw [cons]
        have : storage ([] : Queue k) = 0 := rfl
        omega
      have hb' := QueuePolynomial.mono p (FrontierWeight.initial r) hle
      have hc : c ≤ (QueueOutput.budget k).eval (r.costSize+1) := by
        have hcost := QueueOutput.charge [r] []
        rw [List.append_nil] at hcost
        exact hcost.trans (evalMono _ hle)
      rw [payload,show f = QueueOutput.budget k + iter p (weight k) from rfl,eval_add (p:=QueueOutput.budget k)]
      omega

def continueWith (s : Input) (xs : Bits) (hx : xs = s.encode) : Option (Bits × ℕ) :=
  match h : core s xs hx with
  | none => none
  | some (e,t) => (resume e (legal s xs hx h)).map fun a ↦ (a.1,t+a.2)

def run (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (continueWith z.1 xs (by
    obtain ⟨s,rfl,hs⟩ := h
    simp only [z,DirectHeader.decoded s k hs])).map (fun a ↦ (a.1,z.2+a.2))

theorem written (s : Input) (hs : s.n ≤ k) {e : Result s.n} {t u : ℕ} {ys : Bits}
    (he : core s s.encode rfl = some (e,t))
    (hu : resume e (legal s _ rfl he) = some (ys,u)) :
    run k s.encode ⟨s,rfl,hs⟩ = some (ys,MarkerHeader.cost s+(t+u)) := by
  simp only [run,DirectHeader.decoded s k hs]
  rw [continueWith]
  split
  · rename_i h; rw [he] at h; contradiction
  · rename_i e' t' h
    rw [he] at h
    cases h
    rw [hu]
    rfl

theorem certified (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode a,t) ∧
      TapeEnd.valid A b a ∧ (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := LiveEntry.core_bound k
  obtain ⟨q,hq⟩ := process k
  refine ⟨2*(p+q.comp p),?_⟩
  intro m A b
  let s : Input := ⟨m,k,A,b⟩
  obtain ⟨e,t,ht,hs,hb⟩ := hp A b
  obtain ⟨a,u,hu,ha,hl,hc⟩ := hq A b e hs
  refine ⟨a,MarkerHeader.cost s+(t+u),written s le_rfl ht hu,ha,by omega,?_⟩
  have he := hc.trans (evalMono q ((Nat.le_add_left _ _).trans hb))
  rw [eval_mul,eval_ofNat,eval_add,eval_comp]
  unfold s
  omega

end FlatnessBits.PackedEntry
