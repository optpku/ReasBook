/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Redistribute

namespace CuttingStockProblem.Cells820
variable {m : ℕ} (p : CuttingStockProblem m)

/-- The second list uses exactly one roll per entry. -/
def join (t : p.Table) (u : p.Plan) : p.Table := t ++ u.map (fun s => (s,1))

lemma cost_join (t : p.Table) (u : p.Plan) :
    p.countRolls (join p t u) = p.countRolls t + u.length := by
  simp [join, countRolls, Function.comp_def]

lemma supply_join (t : p.Table) (u : p.Plan) (i : Fin m) :
    p.supplied (join p t u) i = p.supplied t i + (u.map fun s => s.val i).sum := by
  simp [join, supplied, Function.comp_def]

theorem normalize (t : p.Table) :
    ∃ (a : p.Table) (r : p.Plan),
      a.length ≤ (m+2) * t.length ∧ r.length ≤ t.length ∧
      (∀ e ∈ a, e.1 ∈ anchors p) ∧
      p.countRolls (join p a r) = p.countRolls t ∧
      ∀ i, p.supplied (join p a r) i = p.supplied t i := by
  induction t with
  | nil => exact ⟨[],[],by simp,le_rfl,by simp,rfl,fun _ => rfl⟩
  | cons e t ih =>
    obtain ⟨a,r,hl,hr,ha,hc,hs⟩ := ih
    obtain ⟨s,k⟩ := e
    rw [cost_join] at hc
    simp only [supply_join] at hs
    cases k with
    | zero =>
      refine ⟨a,r,?_,?_,ha,?_,?_⟩
      · rw [List.length_cons,Nat.mul_succ]; omega
      · rw [List.length_cons]; omega
      · rw [cost_join,hc]; simp [countRolls]
      · intro i
        rw [supply_join,hs i]
        simp [supplied]
    | succ k =>
      obtain ⟨n,x,b,y,hn,hx,hb,hy⟩ := redistribute p s k
      let q := List.ofFn (fun j => (x j,b j))
      refine ⟨q ++ a, y :: r, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append,List.length_cons,Nat.mul_succ]
        simp only [q,List.length_ofFn]
        omega
      · simpa using hr
      · intro e he
        rcases List.mem_append.mp he with he|he
        · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
          exact hx j
        · exact ha e he
      · rw [cost_join]
        have hq : p.countRolls q = k := by
          simpa [countRolls,q,List.map_ofFn,Function.comp_def,List.sum_ofFn] using hb
        simp only [countRolls, List.map_append, List.sum_append, List.length_cons,
          List.map_cons,List.sum_cons] at hc hq ⊢
        omega
      · intro i
        rw [supply_join]
        have hq : p.supplied q i + y.val i = (k+1) * s.val i := by
          simpa [supplied,q,List.map_ofFn,Function.comp_def,List.sum_ofFn,vec,
            Nat.mul_comm] using hy (some i)
        have hh := hs i
        simp only [supplied, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons] at hh hq ⊢
        rw [Nat.mul_comm (s.val i)]
        omega

/-- Arbitrary integer instances, including empty demand. Only selected
patterns get multiplicity variables. All other rolls can be listed singly. -/
theorem optimal_form :
    ∃ (t : p.Table) (u : p.Plan),
      t.length ≤ (m+2) * 2^m ∧ u.length ≤ 2^m ∧
      (∀ e ∈ t, e.1 ∈ anchors p) ∧
      ExactDemand p.demand (p.tableUsage (join p t u)) ∧
      (p.tableUsage (join p t u)).IsOptimal p.demand := by
  obtain ⟨a,hv,hl,ho⟩ := p.sparse_witness
  obtain ⟨t,u,ht,hu,ha,hc,hs⟩ := normalize p a
  have len := hl.trans p.rowLimit_parity
  have he : ExactDemand p.demand (p.tableUsage (join p t u)) := by
    apply (p.table_exact _).mpr
    intro i
    exact (hs i).trans ((p.table_exact a).mp ((p.valid_iff _).mp hv).2 i)
  refine ⟨t,u,ht.trans (Nat.mul_le_mul_left _ len),hu.trans len,ha,he,
    he.feasible,fun z hz => ?_⟩
  rw [p.table_objective,hc,← p.table_objective]
  exact ho.2 z hz

end CuttingStockProblem.Cells820
