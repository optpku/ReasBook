/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnValues

namespace FlatnessBits.ColumnModel
open Conforti96 RationalOrthogonal Polynomial

/-- The same input-length polynomial works for every matrix dimension. -/
theorem solver : ∃ p q : Polynomial ℕ, ∀ n : ℕ, ∃ s : Solver,
    s.bound = p ∧ s.code = ColumnRun.program n ∧ s.code.length ≤ q.eval n ∧
      ∀ (B : RationalBasis n) (U : Change n),
        s.Produces (BasisFields.source B U) (ColumnRun.result B U) := by
  obtain ⟨p,hp⟩ := ColumnRun.polynomial
  obtain ⟨q,hq⟩ := ColumnSize.polynomial
  refine ⟨p,q,fun n ↦ ⟨⟨ColumnRun.program n,p⟩,rfl,rfl,hq n,?_⟩⟩
  intro B U
  change ColumnRun.Within _ _ _ (p.eval (BasisFields.source B U).length)
  rw [hp]
  exact ColumnRun.executed B U

/-- A successful trial observes precisely the same instruction count. -/
theorem stable (d : ℕ) (xs : Bits) {f g : ℕ} {a b : Bits × ℕ}
    (h : ColumnFetch.executeView d xs f = some a)
    (k : ColumnFetch.executeView d xs g = some b) : a = b := by
  rw [ColumnFetch.agrees] at h k
  exact Option.some.inj ((run_mono h (le_max_left f g)).symm.trans (run_mono k (le_max_right f g)))

def trial (cap d : ℕ) (xs : Bits) :=
  match ColumnFetch.executeView d xs cap with
  | some z => some z
  | none => ColumnFetch.executeView d xs (ColumnRun.limit xs.length)

def values (cap d : ℕ) (xs : Bits) : Option (Table d × ℕ × ℕ) := do
  let (ys,t) ← trial cap d xs
  let (z,[],u) ← ColumnValues.read d ys | none
  return (z,t,u)

theorem same {n : ℕ} (B : RationalBasis n) (U : Change n) (cap : ℕ) :
    trial cap n (BasisFields.source B U) =
      ColumnFetch.executeView n (BasisFields.source B U)
        (ColumnRun.limit (BasisFields.source B U).length) := by
  obtain ⟨t,h⟩ := ColumnRun.executed B U
  rw [← ColumnFetch.agrees] at h
  unfold trial
  split
  · rename_i a ha
    rw [stable _ _ ha h,h]
  · rfl

theorem decoded {n : ℕ} (B : RationalBasis n) (U : Change n) (cap : ℕ) :
    values cap n (BasisFields.source B U) = ColumnValues.run n (BasisFields.source B U) := by
  rw [values,same]
  rfl

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n) (U : Change n)
    (cap : ℕ), ∃ t u, values cap n (BasisFields.source B U) = some (columns B U,t,u) ∧
      (ColumnRun.result B U).length < t ∧ t+u ≤ p.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨p,h⟩ := ColumnValues.certified
  refine ⟨p,?_⟩
  intro n B U cap
  rw [decoded]
  exact h B U

end FlatnessBits.ColumnModel

namespace FlatnessBits.ColumnWire
open Polynomial Conforti96 RationalOrthogonal RationalAdjacent PrintedRun MatrixWrite
open QueueBuild (Writes)

variable {n : ℕ} (B : RationalBasis n) (V : Change n)

def write := WireWriter.join (emit V)
  (WireWriter.collect WireWriter.entry (BasisFields.atoms B.basisMatrix))

noncomputable def writerCost := QueueBuild.pair (QueueBuild.limit SignedOutput.bound)
  (QueueBuild.limit QueueSystem.entryBound)

theorem written : Writes (write B V) (BasisFields.source B V) writerCost := by
  have h := QueueBuild.combine (emit_spec V)
    (QueueBuild.writes QueueSystem.entry rational QueueSystem.entry_spec
      (by intro q; simp [rational,integer]) (BasisFields.atoms B.basisMatrix))
  rw [write,WireWriter.join_eq,WireWriter.collect_eq,WireWriter.entry_eq,BasisFields.layout]
  simpa only [BasisFields.atoms,List.flatMap_assoc,rationals,writerCost] using h

def compute (cap : ℕ) := do
  let (xs,r) := write B V
  let (A,t,u) ← ColumnModel.values cap n xs
  return (A,r+t+u)

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (U : Change d)
    (cap : ℕ), ∃ t, compute A U cap = some (columns A U,t) ∧
      t ≤ p.eval (A.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨p,h⟩ := ColumnModel.certified
  refine ⟨writerCost.comp (3*X)+p,?_⟩
  intro d A U cap
  obtain ⟨v,hv,hw⟩ := written A U
  obtain ⟨t,u,ht,_,hu⟩ := h A U cap
  refine ⟨v+t+u,?_,?_⟩
  · simp only [compute,hv,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rw [eval_add,eval_comp,eval_mul,eval_ofNat,eval_X,Nat.add_assoc]
    refine Nat.add_le_add (hw.trans (evalMono _ ?_)) hu
    rw [BasisFields.size]
    have := MatrixPackets.square U
    omega

end FlatnessBits.ColumnWire

namespace FlatnessBits.ColumnWire
open Conforti96 RationalOrthogonal RationalAdjacent PrintedRun Polynomial
variable {n : ℕ} (B : RationalBasis n) (V : Change n) (cap : ℕ)

/-- Project the observed count only after proving execution succeeded. -/
def cost :=
  ((compute B V cap).get (by
    obtain ⟨_,h⟩ := certified
    obtain ⟨_,he,_⟩ := h B V cap
    rw [he]
    rfl)).2

theorem execution : compute B V cap = some (columns B V,cost B V cap) := by
  obtain ⟨_,h⟩ := certified
  obtain ⟨_,he,_⟩ := h B V cap
  simp only [cost,he]
  rfl

theorem cost_bound : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (U : Change d)
    (m : ℕ), cost A U m ≤ p.eval (A.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨p,h⟩ := certified
  refine ⟨p,?_⟩
  intro d A U m
  obtain ⟨v,he,hv⟩ := h A U m
  simp only [cost,Option.get_of_eq_some _ he]
  exact hv

def trialLimit : ℕ := 10000000

end FlatnessBits.ColumnWire
