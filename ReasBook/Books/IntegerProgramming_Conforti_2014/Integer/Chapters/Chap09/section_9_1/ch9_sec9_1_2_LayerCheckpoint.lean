/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerTrail

/-! Given the local coordinates of a point in each saved queue, run
the existing bit-level back substitution on each selected record.
The accumulated ticks are for these executions, excluding the host
iteration and provision of the coordinates. -/
namespace FlatnessBits.LayerCheckpoint
open BranchTape LiftPath LayerSource LayerReplay LayerForest Polynomial
open FrontierFinish (region amount)
open ResidualStorage (encode)
variable {k : ℕ}

def Input : List (Queue k) → Type
  | [] => Unit
  | rs :: tail => Source rs × Input tail

def Matches (z : Fin k → ℤ) : (qs : List (Queue k)) → Input qs → Prop
  | [], _ => True
  | rs :: tail, x => replay rs z x.1 ∧ Matches z tail x.2

def load (rs : Queue k) (q : Source rs) :=
  let r := rs.get q.1
  let suffix := encode (rs.drop (q.1.val + 1))
  PackedPoint.solve r (Retained.saved r suffix) (vector q.2) (PackedPoint.legal r q.2)

def run : (qs : List (Queue k)) → Input qs → List Bits × ℕ
  | [], _ => ([], 0)
  | rs :: tail, x =>
    let a := load rs x.1
    let b := run tail x.2
    (a.1 :: b.1, a.2 + b.2)

def lengths : (qs : List (Queue k)) → Input qs → ℕ
  | [], _ => 0
  | _ :: tail, x => (vector x.1.2).length + lengths tail x.2

def Common (S : Set (Fin k → ℤ)) (qs : List (Queue k)) :=
  ∀ rs ∈ qs, Separate rs ∧ region rs = S ∧ ∀ r ∈ rs, r.ready

theorem sources {S : Set (Fin k → ℤ)} {qs : List (Queue k)} (h : Common S qs)
    (z : Fin k → ℤ) (hz : z ∈ S) : ∃! x, Matches z qs x := by
  induction qs with
  | nil => exact ⟨(), trivial, fun y _ ↦ Subsingleton.elim (α := Unit) y ()⟩
  | cons rs qs ih =>
    obtain ⟨hs, he, _⟩ := h rs List.mem_cons_self
    obtain ⟨q, hq, hu⟩ := (complete rs hs.1 hs.2 z).mp (he.symm ▸ hz)
    obtain ⟨x, hx, hv⟩ := ih (fun s hm ↦ h s (List.mem_cons_of_mem _ hm))
    refine ⟨(q, x), ⟨hq, hx⟩, ?_⟩
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    exact Prod.ext (hu p hp) (hv y hy)

theorem measured_all (k : ℕ) : ∃ f : Polynomial ℕ, ∀ (S : Set (Fin k → ℤ))
    (qs : List (Queue k)), Common S qs → ∀ b, (qs.map storage).sum ≤ b →
    ∀ z x, Matches z qs x →
      (run qs x).1 = List.replicate qs.length (TapeReplay.encode (some z)) ∧
      (run qs x).2 + lengths qs x + qs.length * EncodingSize.integerVector z ≤
        qs.length * f.eval b := by
  obtain ⟨f, hf⟩ := LayerReplay.measured k
  refine ⟨f, ?_⟩
  intro S qs h b hb z x hx
  induction qs with
  | nil => simp [run, lengths]
  | cons rs qs ih =>
    rw [List.map_cons, List.sum_cons] at hb
    obtain ⟨q, y⟩ := x
    obtain ⟨hq, hy⟩ : replay rs z q ∧ Matches z qs y := hx
    obtain ⟨hm, he⟩ := (replay_iff _ _ _).mp hq
    have hi := rs.get_mem q.1
    obtain ⟨v, hv, _, hu⟩ := hf _ ((h rs List.mem_cons_self).2.2 _ hi) q.2 hm
    have hl : (rs.get q.1).costSize ≤ b := (member rs _ hi).trans
      ((Nat.le_add_right (amount rs) rs.length).trans ((Nat.le_add_right _ _).trans hb))
    have ha := hu.trans (evalMono f hl)
    change (rs.get q.1).path.apply q.2 = z at he
    rw [he] at ha hv
    obtain ⟨hw, hc⟩ := ih (fun s hs ↦ h s (List.mem_cons_of_mem _ hs)) (by omega) y hy
    have hv' : load rs q = (TapeReplay.encode (some z), v) := hv _
    simp only [run, lengths, hv', hw, List.length_cons, List.replicate_succ, Nat.succ_mul]
    exact ⟨trivial, by omega⟩

end FlatnessBits.LayerCheckpoint
