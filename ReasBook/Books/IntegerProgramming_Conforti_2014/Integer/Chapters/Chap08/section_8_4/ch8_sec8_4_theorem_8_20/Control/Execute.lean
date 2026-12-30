/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Control.Loop

namespace CuttingStockProblem.Cells820.Control
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- Input layout: shared linked table of programs, demand fields in order,
linked job headers. The list argument is a representation, not an oracle:
the entry theorems instantiate it with precisely the fields of p. -/
def execute (d : Deck) (fields : List ℕ) (l : List (Job p)) :
    Option (Option p.Table × Bill) := do
  let g := total fields
  let n := depth g.1
  let (a,s) ← loop p d l n.1 0 g.1
  return (a,s.tick (g.2+n.2+3))

def rounds := (goal p).log2+2
def overhead (m L : ℕ) :=
  (m+L+3)*roundsCost (m+L+1) + (m*(m+L+1+2)+1+(m+L+3)+3)

lemma rounds_le {L : ℕ} (h : p.fieldBits ≤ L) : rounds p ≤ m+L+3 := by
  have hg := log_le (power p).2.2.le
  unfold digits at hg
  unfold rounds
  omega

theorem execute_spec (ok : Certified bank) (S : Polynomial ℕ) (L : ℕ)
    (hL : p.fieldBits ≤ L) (l : List (Job p)) (hd : Sized p l) (he : Encoded p l (S.eval L)) :
    ∃ a s, execute p (deck bank) (List.ofFn p.demand) l = some (a,s) ∧
      path p bank l ((goal p).log2+1) 0 (goal p) = a.map (fun t => (t,s.solver)) ∧
      s.fits (rounds p*l.length) ((rate bank S).eval L) (overhead m L) := by
  obtain ⟨hg,ht⟩ := total_spec (List.ofFn p.demand) (digits p) (power p).2.2
  change (total (List.ofFn p.demand)).1 = goal p at hg
  rw [List.length_ofFn] at ht
  obtain ⟨a,s,hs,hpath,hf⟩ :=
    loop_spec p bank ok S L l hd he ((goal p).log2+1) 0 (goal p)
      (Nat.zero_le _) le_rfl (by rw [Nat.zero_add]; exact Nat.lt_log2_self)
  refine ⟨a,s.tick ((total (List.ofFn p.demand)).2+((goal p).log2+1)+3),
    by simp [execute,hg,depth_spec,hs],hpath,?_⟩
  apply Bill.more hf
  have hr := rounds_le p hL
  have hw : digits p ≤ m+L+1 := by unfold digits; omega
  unfold overhead roundsCost
  exact Nat.add_le_add (Nat.mul_le_mul hr (by gcongr))
    (Nat.add_le_add_right (Nat.add_le_add (ht.trans (by gcongr))
      ((Nat.le_succ _).trans hr)) _)

/-- Proof-side size parameter only. In dimension zero the variable count
does not bound q.2. Keep the actual maximal message size available even
for job lists unrelated to the textbook enumeration. -/
noncomputable def peak (l : List (Job p)) : ℕ :=
  l.toFinset.sup fun q => (Finset.range (goal p+1)).sup fun B => (payload p q B).length

theorem peak_spec (l : List (Job p)) : Encoded p l (peak p l) := by
  intro q hq B hB
  exact (Finset.le_sup (f := fun r => (payload p q r).length)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hB))).trans
      (Finset.le_sup (f := fun j => (Finset.range (goal p+1)).sup fun r =>
        (payload p j r).length) (List.mem_toFinset.mpr hq))

noncomputable def baseCost (m : ℕ) : Polynomial ℕ :=
  (C m + X + C 3)*(C 2*(C m+X+C 1)+C 9) +
    (C m * (C m+X+C 1+C 2)+C 1+(C m+X+C 3)+C 3)

lemma base_eval (m L : ℕ) : (baseCost m).eval L = overhead m L := by
  simp only [baseCost,overhead,roundsCost,eval_add,eval_mul,eval_X,eval_C]

/-- Any payload majorant S and total job-visit majorant N may be used.
This polynomial includes solver instructions, not construction or parsing. -/
noncomputable def budget (S N : Polynomial ℕ) := N * rate bank S + baseCost m

theorem bounded (ok : Certified bank) (S N : Polynomial ℕ) (L : ℕ)
    (hL : p.fieldBits ≤ L) (l : List (Job p)) (hd : Sized p l)
    (he : Encoded p l (S.eval L)) (hn : rounds p*l.length ≤ N.eval L) :
    ∃ a s, execute p (deck bank) (List.ofFn p.demand) l = some (a,s) ∧
      path p bank l ((goal p).log2+1) 0 (goal p) = a.map (fun t => (t,s.solver)) ∧
      s.solver.calls ≤ rounds p * l.length ∧ s.solver.calls ≤ s.solver.instructions ∧
      s.localSteps+s.solver.instructions ≤ (budget bank S N).eval L := by
  obtain ⟨a,s,hs,hp,hc,hk,hw⟩ := execute_spec p bank ok S L hL l hd he
  refine ⟨a,s,hs,hp,hc,hk,hw.trans ?_⟩
  rw [budget,eval_add,eval_mul,base_eval]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hc.trans hn)) _

noncomputable def extent (l : List (Job p)) := p.fieldBits+l.length+peak p l

theorem all_lists (ok : Certified bank) (l : List (Job p)) (hd : Sized p l) :
    ∃ a s, execute p (deck bank) (List.ofFn p.demand) l = some (a,s) ∧
      path p bank l ((goal p).log2+1) 0 (goal p) = a.map (fun t => (t,s.solver)) ∧
      s.solver.calls ≤ rounds p * l.length ∧ s.solver.calls ≤ s.solver.instructions ∧
      s.localSteps+s.solver.instructions ≤
        (budget bank X ((C m + X + C 3)*X)).eval (extent p l) := by
  have hL : p.fieldBits ≤ extent p l := by unfold extent; omega
  apply bounded p bank ok _ _ _ hL l hd
  · intro q hq B hb
    rw [eval_X]
    exact (peak_spec p l q hq B hb).trans (Nat.le_add_left _ _)
  · simp only [eval_add,eval_mul,eval_C,eval_X]
    exact Nat.mul_le_mul (rounds_le p hL) (by unfold extent; omega)

theorem standard (ok : Certified bank) :
    ∃ t s, execute p (deck bank) (List.ofFn p.demand) (jobs p) = some (some t,s) ∧
      solve p bank = some (t,s.solver) ∧ Within p bank s.solver (rounds p * (jobs p).length) ∧
      s.localSteps+s.solver.instructions ≤
        (budget bank (sizePoly m) (countPoly m)).eval p.fieldBits ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨a,s,hs,hp,_,_,hw⟩ :=
    bounded p bank ok (sizePoly m) (countPoly m) p.fieldBits le_rfl (jobs p)
      (fun q h => (job_size p q h).1)
      (by rw [poly_size]; exact fun _ h _ hb => payload_bound p h hb)
      (by rw [poly_count]; exact count_bound p)
  rw [path_jobs] at hp
  change solve p bank = _ at hp
  obtain ⟨t,u,hu,hv,ho⟩ := solve_spec p bank ok
  rw [hu] at hp
  cases a with
  | none => contradiction
  | some a =>
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    exact ⟨t,s,hs,hu,hv,hw,ho⟩

theorem fixed_control (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
    ∃ t s, execute q (deck e) (List.ofFn q.demand) (jobs q) = some (some t,s) ∧
      solve q e = some (t,s.solver) ∧ Within q e s.solver (rounds q * (jobs q).length) ∧
      s.localSteps+s.solver.instructions ≤ P.eval q.fieldBits ∧
      ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,he⟩ := bank_exists m
  exact ⟨e,budget e (sizePoly m) (countPoly m),he,fun q => standard q e he⟩

end CuttingStockProblem.Cells820.Control
