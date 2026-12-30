/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Rows

namespace Subtour723
open FixedQuery EncodingSize
open scoped Matrix
variable {n m : ℕ}

/-- The explicit graph input uses a vertex and an edge list, with each
endpoint in binary. Vertex records include isolates. -/
def graphBits (n m : ℕ) := n + m + 2 + m * (2*n.size)

def poly (E : Edges n m) : Set (Fin m → ℝ) :=
  {z | (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∀ v, total (inc E v) z = 2) ∧
    ∀ c, Proper (List.finRange n) c → 2 ≤ total (cut E c) z}

def finish (E : Edges n m) (q : Fin m → ℚ) : Action m × ℕ :=
  if 2 ≤ n then
    let c := minCut E q
    let a := checkRows q [lo (cut E c.1)]
    (a.1,scans n m + c.2 + a.2)
  else (.inside,scans n m)

def finalBits (n m l : ℕ) :=
  scans n m + (scans n m + n * roundBits n m l) + (1 + rowOverhead (l + m*4 + 4))

lemma finish_spec (E : Edges n m) (q : Fin m → ℚ)
    (h : ∀ r ∈ initial E, Holds r (realVec q)) :
    Separates (poly E) q (finish E q).1 ∧ (finish E q).2 ≤ finalBits n m (rationalVector q) := by
  obtain ⟨h0,hd⟩ := (initial_iff E _).mp h
  unfold finish
  split
  next hn =>
    have hx (i : Fin m) : 0 ≤ q i := by
      have hi : 0 ≤ (q i : ℝ) := (h0 i).1
      exact_mod_cast hi
    obtain ⟨hb,ht⟩ := minCut_spec E q hx
    have hm := hb hn
    refine ⟨tests_spec _ _ ?_ ?_,?_⟩
    · intro r hr z hz
      rw [List.mem_singleton.mp hr,holds_lo]
      exact hz.2.2 _ hm.proper
    · intro hh
      refine ⟨h0,hd,fun c hc => ?_⟩
      have hb := (holds_lo _ _).mp (hh _ (List.mem_singleton_self _))
      rw [total_cast] at hb ⊢
      exact hb.trans (by exact_mod_cast hm.least c hc)
    · apply Nat.add_le_add (Nat.add_le_add le_rfl ht)
      simpa only [List.length_singleton,one_mul] using
        tests_cost q [lo (cut E (minCut E q).1)] (by simp [small_lo])
  next hn =>
    refine ⟨⟨h0,hd,?_⟩,by unfold finalBits; dsimp; omega⟩
    rintro c ⟨u,_,v,_,hne⟩
    have e : u = v := by omega
    exact (hne (congrArg c e)).elim

/-- Read the two lists and the query, prepare the local row masks, then
test only box constraints and degrees. Run one minimum cut only after success. -/
def setup (n m l : ℕ) := graphBits n m + l + (m+m+n+n+1)*scans n m

def separate (E : Edges n m) (q : Fin m → ℚ) : Action m × ℕ :=
  let a := checkRows q (initial E)
  let w := setup n m (rationalVector q) + a.2
  match a.1 with
  | .inside =>
    let b := finish E q
    (b.1,w+b.2)
  | t => (t,w)

def budget (n m l : ℕ) :=
  setup n m l + (1 + (m+m+n+n)*rowOverhead (l + m*4 + 4)) + finalBits n m l

theorem separate_spec (E : Edges n m) (q : Fin m → ℚ) :
    Separates (poly E) q (separate E q).1 ∧
    (separate E q).2 ≤ budget n m (rationalVector q) := by
  let P := {z | ∀ r ∈ initial E, Holds r z}
  have h := tests_spec (P:=P) q (initial E) (fun r hr _ hz => hz r hr) id
  have hsub : poly E ⊆ P := fun z hz => (initial_iff E z).mpr ⟨hz.1,hz.2.1⟩
  have ht := tests_cost q _ (initial_small E)
  rw [show (initial E).length = m+m+n+n by simp [initial,Nat.add_assoc]] at ht
  unfold separate budget
  dsimp only
  cases e : (checkRows q (initial E)).1 <;> rw [e] at h
  case inside =>
    obtain ⟨ok,hb⟩ := finish_spec E q h
    exact ⟨ok,Nat.add_le_add (Nat.add_le_add le_rfl ht) hb⟩
  case cut a b =>
    exact ⟨⟨fun z hz => h.1 z (hsub hz),h.2⟩,(Nat.add_le_add le_rfl ht).trans (Nat.le_add_right _ _)⟩
  all_goals contradiction

theorem written (E : Edges n m) (q : Fin m → ℚ) {a : Fin m → ℚ} {b : ℚ}
    (h : (separate E q).1 = .cut a b) : rationalVector a ≤ (separate E q).2 := by
  unfold separate at *
  dsimp only at h ⊢
  cases e : (checkRows q (initial E)).1 <;> rw [e] at h <;> dsimp only at h ⊢
  case inside =>
    unfold finish at h ⊢
    split at h
    next h' =>
      rw [if_pos h']
      exact (tests_written _ _ h).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
    next => contradiction
  case cut =>
    exact (tests_written q (initial E) (e.trans h)).trans (Nat.le_add_left _ _)
  all_goals contradiction

end Subtour723
