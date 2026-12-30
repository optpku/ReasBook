/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_4.ch4_sec4_4_corollary_4_19
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.incident_edge_finset
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Coordinates
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.MinimumCost

open SimpleGraph
open scoped BigOperators Matrix

noncomputable section

attribute [local instance] Classical.propDecidable

section Example_7_23

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The undirected subtour-elimination polytope: edge weights in [0,1] on `G` satisfying the
degree equations and every nontrivial subtour cut inequality. -/
def subtourEliminationPolytope (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  {x |
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ v : V, (incidentEdgeFinset G v).sum x = 2) ∧
        ∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
          2 ≤ (δ[G] (S : Set V)).sum x}

/-- Membership in `subtourEliminationPolytope G` is exactly the conjunction of the edge bounds,
degree equations, and all proper nonempty subtour cut inequalities. -/
theorem mem_subtourEliminationPolytope_iff
    {G : SimpleGraph V}
    {x : G.edgeSet → ℝ} :
    x ∈ subtourEliminationPolytope G ↔
      (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
        (∀ v : V, (incidentEdgeFinset G v).sum x = 2) ∧
          (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
            2 ≤ (δ[G] (S : Set V)).sum x) := by
  rfl

/-- The two-point example shows why the upper bound of (7.21) may not
simply be dropped when the vertex count is unrestricted. -/
theorem Subtour723.two_vertex_box :
    let E : Subtour723.Edges 2 1 := fun _ => (0,1)
    let z : Fin 1 → ℝ := fun _ => 2
    (∀ i, 0 ≤ z i) ∧ (∀ v, Subtour723.total (Subtour723.inc E v) z = 2) ∧
    (∀ c, Subtour723.Proper (List.finRange 2) c → 2 ≤ Subtour723.total (Subtour723.cut E c) z) ∧
    z ∉ Subtour723.poly E := by
  dsimp only
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro v
    fin_cases v <;> simp [Subtour723.total_eq,Subtour723.inc]
  · rintro c ⟨u,_,v,_,hne⟩
    have h : c 0 ≠ c 1 := by fin_cases u <;> fin_cases v <;> simp_all [ne_comm]
    simp [Subtour723.total_eq,Subtour723.cut,h]
  · intro h
    exact (by norm_num : ¬ (2:ℝ) ≤ 1) (h.1 0).2

private theorem subtour_singleton (G : SimpleGraph V) (v : V) :
    δ[G] (({v} : Finset V) : Set V) = incidentEdgeFinset G v := by
  ext e
  have eq : s(e.1.out.1,e.1.out.2) = (e : Sym2 V) := e.1.out_eq
  have he : s(e.1.out.1,e.1.out.2) ∈ G.edgeSet := by rw [eq]; exact e.2
  have hne := ((SimpleGraph.mem_edgeSet (G:=G) (v:=e.1.out.1) (w:=e.1.out.2)).mp he).ne
  rw [Subtour723.mem_cross _ _ _ _ e.1.out_eq,mem_incidentEdgeFinset_iff,← e.1.out_eq,
    Sym2.mem_iff]
  simp only [Finset.mem_singleton]
  grind

/-- Literal form of (7.21), including the upper bound on every edge.
Singletons and their complements contribute exactly a degree equation. -/
theorem subtourEliminationPolytope_721 (G : SimpleGraph V) (x : G.edgeSet → ℝ) :
    x ∈ subtourEliminationPolytope G ↔
      (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ v, (incidentEdgeFinset G v).sum x = 2) ∧
      ∀ S : Finset V, 2 ≤ S.card → S.card ≤ Fintype.card V - 2 →
        2 ≤ (δ[G] (S : Set V)).sum x := by
  constructor
  · rintro ⟨hb,hd,hc⟩
    exact ⟨hb,hd,fun S h k => hc S (Finset.card_pos.mp (by omega)) (by omega)⟩
  · rintro ⟨hb,hd,hc⟩
    refine ⟨hb,hd,fun S h k => ?_⟩
    have hs := Finset.card_pos.mpr h
    by_cases ht : S.card = 1
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp ht
      rw [subtour_singleton,hd]
    by_cases hu : S.card ≤ Fintype.card V - 2
    · exact hc S (by omega) hu
    have hv : Sᶜ.card = 1 := by rw [Finset.card_compl]; omega
    obtain ⟨v,he⟩ := Finset.card_eq_one.mp hv
    have eq : δ[G] (S : Set V) = δ[G] (↑(Sᶜ) : Set V) := by
      ext e
      rw [Subtour723.mem_cross _ _ _ _ e.1.out_eq,Subtour723.mem_cross _ _ _ _ e.1.out_eq]
      simp only [Finset.mem_compl]
      tauto
    rw [eq,he,subtour_singleton,hd]

private noncomputable abbrev graphEdgeCoordinateReindex (G : SimpleGraph V) :
    (Fin (Fintype.card G.edgeSet) → ℝ) ≃ₗ[ℝ] (G.edgeSet → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet)

omit [DecidableEq V] in
/-- Helper for Example 7.23: evaluating the reindexed `Fin`-vector at an edge recovers the
matching native edge coordinate. -/
@[simp] private theorem graphEdgeCoordinateReindex_apply
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (e : G.edgeSet) :
    graphEdgeCoordinateReindex G y e = y ((Fintype.equivFin G.edgeSet) e) := by
  -- This is the defining formula of `LinearEquiv.funCongrLeft`.
  rw [graphEdgeCoordinateReindex, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- The canonical `Fin`-indexed view of `subtourEliminationPolytope G`, obtained by reindexing
edge coordinates along `Fintype.equivFin G.edgeSet`. -/
noncomputable def subtourEliminationPolytopeReindexed
    (G : SimpleGraph V) :
    Set (Fin (Fintype.card G.edgeSet) → ℝ) :=
  (graphEdgeCoordinateReindex G).symm '' subtourEliminationPolytope G

/-- Membership in the reindexed subtour-elimination polytope means that the corresponding native
edge-coordinate vector lies in `subtourEliminationPolytope G`. -/
theorem mem_subtourEliminationPolytopeReindexed_iff
    {G : SimpleGraph V}
    {y : Fin (Fintype.card G.edgeSet) → ℝ} :
    y ∈ subtourEliminationPolytopeReindexed G ↔
      graphEdgeCoordinateReindex G y ∈ subtourEliminationPolytope G := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [LinearEquiv.apply_symm_apply]
    exact hx
  · intro hy
    have hsymm :
        (graphEdgeCoordinateReindex G).symm (graphEdgeCoordinateReindex G y) = y := by
      exact LinearEquiv.symm_apply_apply (graphEdgeCoordinateReindex G) y
    exact ⟨graphEdgeCoordinateReindex G y, hy, hsymm⟩

private abbrev ProperSubtourSet (V : Type u) [Fintype V] :=
  {S : Finset V // S.Nonempty ∧ S.card < Fintype.card V}

private abbrev SubtourConstraintRow (G : SimpleGraph V) :=
  (G.edgeSet ⊕ G.edgeSet) ⊕ (V ⊕ (V ⊕ ProperSubtourSet V))

private noncomputable abbrev subtourConstraintRows (G : SimpleGraph V) : ℕ :=
  Fintype.card (SubtourConstraintRow G)

private noncomputable def subtourConstraintMatrix
    (G : SimpleGraph V) :
    Matrix (Fin (subtourConstraintRows G)) (Fin (Fintype.card G.edgeSet)) ℚ :=
  fun i j ↦
    let row := (Fintype.equivFin (SubtourConstraintRow G)).symm i
    let e := (Fintype.equivFin G.edgeSet).symm j
    match row with
    | Sum.inl (Sum.inl e₀) => if e = e₀ then -1 else 0
    | Sum.inl (Sum.inr e₀) => if e = e₀ then 1 else 0
    | Sum.inr (Sum.inl v) => if (e : Sym2 V) ∈ G.incidenceSet v then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl v)) => if (e : Sym2 V) ∈ G.incidenceSet v then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr S)) =>
        if e ∈ δ[G] (S.1 : Set V) then -1 else 0

private noncomputable def subtourConstraintRhs
    (G : SimpleGraph V) :
    Fin (subtourConstraintRows G) → ℚ :=
  fun i ↦
    match (Fintype.equivFin (SubtourConstraintRow G)).symm i with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr _) => 1
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr (Sum.inl _)) => -2
    | Sum.inr (Sum.inr (Sum.inr _)) => -2

/-- Helper for Example 7.23: the row encoding of the coordinatewise nonnegativity inequality
`-x_e ≤ 0`. -/
private abbrev subtourConstraintNonnegRow
    (G : SimpleGraph V)
    (e : G.edgeSet) : SubtourConstraintRow G :=
  Sum.inl (Sum.inl e)

/-- Helper for Example 7.23: the row encoding of the degree upper bound
`∑_{e incident to v} x_e ≤ 2`. -/
private abbrev subtourConstraintDegreeUpperRow
    (G : SimpleGraph V)
    (v : V) : SubtourConstraintRow G :=
  Sum.inr (Sum.inl v)

/-- Helper for Example 7.23: the row encoding of the degree lower bound
`-∑_{e incident to v} x_e ≤ -2`. -/
private abbrev subtourConstraintDegreeLowerRow
    (G : SimpleGraph V)
    (v : V) : SubtourConstraintRow G :=
  Sum.inr (Sum.inr (Sum.inl v))

/-- Helper for Example 7.23: the row encoding of the subtour-cut inequality
`-(δ[G] S).sum x ≤ -2`. -/
private abbrev subtourConstraintCutRow
    (G : SimpleGraph V)
    (S : ProperSubtourSet V) : SubtourConstraintRow G :=
  Sum.inr (Sum.inr (Sum.inr S))

/-- Helper for Example 7.23: evaluating a reindexed matrix row is the corresponding native
edge-coordinate sum. -/
private theorem subtourConstraintRowEvalNative
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (row : SubtourConstraintRow G) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G)) row) =
      ∑ e : G.edgeSet,
        (((subtourConstraintMatrix G)
            ((Fintype.equivFin (SubtourConstraintRow G)) row)
            ((Fintype.equivFin G.edgeSet) e) : ℚ) : ℝ) *
          graphEdgeCoordinateReindex G y e := by
  -- Reindex the ambient `Fin`-sum back to the native edge owner `G.edgeSet`.
  rw [Matrix.mulVec, dotProduct]
  symm
  exact Fintype.sum_equiv (Fintype.equivFin G.edgeSet) _ _ fun e ↦ by
    simp [graphEdgeCoordinateReindex_apply]

/-- Helper for Example 7.23: the nonnegativity row for `e` evaluates to `-x_e`. -/
private theorem subtourConstraintNonnegRowEval
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (e : G.edgeSet) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintNonnegRow G e)) =
      -graphEdgeCoordinateReindex G y e := by
  -- Only the chosen edge contributes, with coefficient `-1`.
  rw [subtourConstraintRowEvalNative]
  calc
    ∑ e' : G.edgeSet,
        (((subtourConstraintMatrix G)
            ((Fintype.equivFin (SubtourConstraintRow G))
              (subtourConstraintNonnegRow G e))
            ((Fintype.equivFin G.edgeSet) e') : ℚ) : ℝ) *
          graphEdgeCoordinateReindex G y e' =
      ∑ e' : G.edgeSet,
        if e' = e then -graphEdgeCoordinateReindex G y e' else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e' he'
          by_cases hee : e' = e
          · simp [subtourConstraintMatrix, subtourConstraintNonnegRow, hee]
          · simp [subtourConstraintMatrix, subtourConstraintNonnegRow, hee]
    _ = -graphEdgeCoordinateReindex G y e := by
          rw [Fintype.sum_eq_single e]
          · simp
          · intro e' he'
            simp [he']

private theorem subtourConstraintUpperRowEval (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ) (e : G.edgeSet) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G)) (.inl (.inr e))) =
      graphEdgeCoordinateReindex G y e := by
  rw [subtourConstraintRowEvalNative,Fintype.sum_eq_single e]
  · simp [subtourConstraintMatrix]
  · intro j hj
    simp [subtourConstraintMatrix,hj]

/-- Helper for Example 7.23: the positive degree row at `v` evaluates to the incident-edge sum. -/
private theorem subtourConstraintDegreeUpperRowEval
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (v : V) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintDegreeUpperRow G v)) =
      (incidentEdgeFinset G v).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := by
  -- The positive degree row is the indicator of the incident-edge finset.
  rw [subtourConstraintRowEvalNative]
  calc
    ∑ e : G.edgeSet,
        (((subtourConstraintMatrix G)
            ((Fintype.equivFin (SubtourConstraintRow G))
              (subtourConstraintDegreeUpperRow G v))
            ((Fintype.equivFin G.edgeSet) e) : ℚ) : ℝ) *
          graphEdgeCoordinateReindex G y e =
      ∑ e : G.edgeSet,
        if e ∈ incidentEdgeFinset G v then graphEdgeCoordinateReindex G y e else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hinc : (e : Sym2 V) ∈ G.incidenceSet v
          · have hmem : e ∈ incidentEdgeFinset G v := by
              simpa [SimpleGraph.edge_mem_incidenceSet_iff, mem_incidentEdgeFinset_iff] using hinc
            simp [subtourConstraintMatrix, subtourConstraintDegreeUpperRow, hinc, hmem]
          · have hmem : e ∉ incidentEdgeFinset G v := by
              simpa [SimpleGraph.edge_mem_incidenceSet_iff, mem_incidentEdgeFinset_iff] using hinc
            simp [subtourConstraintMatrix, subtourConstraintDegreeUpperRow, hinc, hmem]
    _ = (incidentEdgeFinset G v).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := by
          rw [← Finset.sum_filter]
          simp

/-- Helper for Example 7.23: the negative degree row at `v` evaluates to the negative
incident-edge sum. -/
private theorem subtourConstraintDegreeLowerRowEval
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (v : V) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintDegreeLowerRow G v)) =
      -(incidentEdgeFinset G v).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := by
  -- The negative degree row is the same indicator with coefficient `-1`.
  rw [subtourConstraintRowEvalNative]
  calc
    ∑ e : G.edgeSet,
        (((subtourConstraintMatrix G)
            ((Fintype.equivFin (SubtourConstraintRow G))
              (subtourConstraintDegreeLowerRow G v))
            ((Fintype.equivFin G.edgeSet) e) : ℚ) : ℝ) *
          graphEdgeCoordinateReindex G y e =
      ∑ e : G.edgeSet,
        if e ∈ incidentEdgeFinset G v then -graphEdgeCoordinateReindex G y e else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hinc : (e : Sym2 V) ∈ G.incidenceSet v
          · have hmem : e ∈ incidentEdgeFinset G v := by
              simpa [SimpleGraph.edge_mem_incidenceSet_iff, mem_incidentEdgeFinset_iff] using hinc
            simp [subtourConstraintMatrix, subtourConstraintDegreeLowerRow, hinc, hmem]
          · have hmem : e ∉ incidentEdgeFinset G v := by
              simpa [SimpleGraph.edge_mem_incidenceSet_iff, mem_incidentEdgeFinset_iff] using hinc
            simp [subtourConstraintMatrix, subtourConstraintDegreeLowerRow, hinc, hmem]
    _ = -(incidentEdgeFinset G v).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := by
          rw [← Finset.sum_filter]
          simp [Finset.sum_neg_distrib]

/-- Helper for Example 7.23: the cut row for `S` evaluates to the negative cut-edge sum. -/
private theorem subtourConstraintCutRowEval
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (S : ProperSubtourSet V) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintCutRow G S)) =
      -(δ[G] (S.1 : Set V)).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := by
  -- The cut row is the indicator of the cut, again with coefficient `-1`.
  rw [subtourConstraintRowEvalNative]
  calc
    ∑ e : G.edgeSet,
        (((subtourConstraintMatrix G)
            ((Fintype.equivFin (SubtourConstraintRow G))
              (subtourConstraintCutRow G S))
            ((Fintype.equivFin G.edgeSet) e) : ℚ) : ℝ) *
          graphEdgeCoordinateReindex G y e =
      ∑ e : G.edgeSet,
        if e ∈ δ[G] (S.1 : Set V) then -graphEdgeCoordinateReindex G y e else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hcut : e ∈ δ[G] (S.1 : Set V)
          · simp [subtourConstraintMatrix, subtourConstraintCutRow, hcut]
          · simp [subtourConstraintMatrix, subtourConstraintCutRow, hcut]
    _ = -(δ[G] (S.1 : Set V)).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := by
          rw [← Finset.sum_filter]
          simp [Finset.sum_neg_distrib]

/-- Helper for Example 7.23: the explicit rational matrix presentation encodes exactly the native
subtour inequalities after reindexing coordinates. -/
private theorem graphEdgeCoordinateReindex_mem_subtourConstraintPresentation_iff
    (G : SimpleGraph V)
    {y : Fin (Fintype.card G.edgeSet) → ℝ} :
    graphEdgeCoordinateReindex G y ∈ subtourEliminationPolytope G ↔
      y ∈ rational_matrix_polyhedron (subtourConstraintMatrix G) (subtourConstraintRhs G) := by
  constructor
  · intro hy
    rcases (mem_subtourEliminationPolytope_iff).1 hy with ⟨hy_nonneg, hy_degree, hy_cut⟩
    rw [mem_rational_matrix_polyhedron]
    intro i
    let row : SubtourConstraintRow G := (Fintype.equivFin (SubtourConstraintRow G)).symm i
    match hrow : row with
    | Sum.inl (Sum.inr e) =>
        have hi : (Fintype.equivFin (SubtourConstraintRow G)) (.inl (.inr e)) = i :=
          (congrArg (Fintype.equivFin (SubtourConstraintRow G)) hrow).symm.trans
            (Equiv.apply_symm_apply _ _)
        rw [← hi,subtourConstraintUpperRowEval]
        simpa [subtourConstraintRhs] using (hy_nonneg e).2
    | Sum.inl (Sum.inl e) =>
        have hrow' :
            (Fintype.equivFin (SubtourConstraintRow G)).symm i =
              subtourConstraintNonnegRow G e := by
          simpa [row, subtourConstraintNonnegRow] using hrow
        have hi :
            (Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintNonnegRow G e) = i := by
          exact
            (congrArg (Fintype.equivFin (SubtourConstraintRow G)) hrow').symm.trans
              (Equiv.apply_symm_apply (Fintype.equivFin (SubtourConstraintRow G)) i)
        have hrowEval :
            (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i =
              -graphEdgeCoordinateReindex G y e := by
          rw [← hi]
          exact subtourConstraintNonnegRowEval G y e
        have hrhs :
            ((subtourConstraintRhs G i : ℚ) : ℝ) = 0 := by
          rw [← hi]
          simp [subtourConstraintRhs, subtourConstraintNonnegRow]
        -- The nonnegativity hypothesis is exactly the negated row inequality.
        calc
          (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i
              = -graphEdgeCoordinateReindex G y e := hrowEval
          _ ≤ 0 := by linarith [(hy_nonneg e).1]
          _ = ((subtourConstraintRhs G i : ℚ) : ℝ) := hrhs.symm
          _ = (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := rfl
          _ ≤ (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := le_rfl
    | Sum.inr (Sum.inl v) =>
        have hrow' :
            (Fintype.equivFin (SubtourConstraintRow G)).symm i =
              subtourConstraintDegreeUpperRow G v := by
          simpa [row, subtourConstraintDegreeUpperRow] using hrow
        have hi :
            (Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintDegreeUpperRow G v) = i := by
          exact
            (congrArg (Fintype.equivFin (SubtourConstraintRow G)) hrow').symm.trans
              (Equiv.apply_symm_apply (Fintype.equivFin (SubtourConstraintRow G)) i)
        have hrowEval :
            (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i =
              (incidentEdgeFinset G v).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := by
          rw [← hi]
          exact subtourConstraintDegreeUpperRowEval G y v
        have hrhs :
            ((subtourConstraintRhs G i : ℚ) : ℝ) = 2 := by
          rw [← hi]
          simp [subtourConstraintRhs, subtourConstraintDegreeUpperRow]
        -- The stored upper-degree row is one half of the degree equation.
        calc
          (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i
              = (incidentEdgeFinset G v).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := hrowEval
          _ = 2 := hy_degree v
          _ = ((subtourConstraintRhs G i : ℚ) : ℝ) := hrhs.symm
          _ = (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := rfl
          _ ≤ (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := le_rfl
    | Sum.inr (Sum.inr (Sum.inl v)) =>
        have hrow' :
            (Fintype.equivFin (SubtourConstraintRow G)).symm i =
              subtourConstraintDegreeLowerRow G v := by
          simpa [row, subtourConstraintDegreeLowerRow] using hrow
        have hi :
            (Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintDegreeLowerRow G v) = i := by
          exact
            (congrArg (Fintype.equivFin (SubtourConstraintRow G)) hrow').symm.trans
              (Equiv.apply_symm_apply (Fintype.equivFin (SubtourConstraintRow G)) i)
        have hrowEval :
            (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i =
              -(incidentEdgeFinset G v).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := by
          rw [← hi]
          exact subtourConstraintDegreeLowerRowEval G y v
        have hrhs :
            ((subtourConstraintRhs G i : ℚ) : ℝ) = -2 := by
          rw [← hi]
          norm_num [subtourConstraintRhs, subtourConstraintDegreeLowerRow]
        -- The stored lower-degree row is the other half of the same degree equation.
        calc
          (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i
              = -(incidentEdgeFinset G v).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := hrowEval
          _ = -2 := by rw [hy_degree v]
          _ = ((subtourConstraintRhs G i : ℚ) : ℝ) := hrhs.symm
          _ = (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := rfl
          _ ≤ (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := le_rfl
    | Sum.inr (Sum.inr (Sum.inr S)) =>
        have hrow' :
            (Fintype.equivFin (SubtourConstraintRow G)).symm i =
              subtourConstraintCutRow G S := by
          simpa [row, subtourConstraintCutRow] using hrow
        have hi :
            (Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintCutRow G S) = i := by
          exact
            (congrArg (Fintype.equivFin (SubtourConstraintRow G)) hrow').symm.trans
              (Equiv.apply_symm_apply (Fintype.equivFin (SubtourConstraintRow G)) i)
        have hrowEval :
            (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i =
              -(δ[G] (S.1 : Set V)).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := by
          rw [← hi]
          exact subtourConstraintCutRowEval G y S
        have hrhs :
            ((subtourConstraintRhs G i : ℚ) : ℝ) = -2 := by
          rw [← hi]
          norm_num [subtourConstraintRhs, subtourConstraintCutRow]
        -- The cut rows are exactly the subtour inequalities.
        calc
          (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i
              = -(δ[G] (S.1 : Set V)).sum (fun e ↦ graphEdgeCoordinateReindex G y e) := hrowEval
          _ ≤ -2 := by linarith [hy_cut S.1 S.2.1 S.2.2]
          _ = ((subtourConstraintRhs G i : ℚ) : ℝ) := hrhs.symm
          _ = (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := rfl
          _ ≤ (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := le_rfl
  · intro hy
    rw [mem_rational_matrix_polyhedron] at hy
    refine (mem_subtourEliminationPolytope_iff).2 ?_
    constructor
    · intro e
      have hineq :=
        hy ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintNonnegRow G e))
      have hrow := subtourConstraintNonnegRowEval G y e
      have hrhs :
          ((subtourConstraintRhs G
              ((Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintNonnegRow G e)) : ℚ) : ℝ) = 0 := by
        simp [subtourConstraintRhs, subtourConstraintNonnegRow]
      refine ⟨by linarith,?_⟩
      have hu := hy ((Fintype.equivFin (SubtourConstraintRow G)) (.inl (.inr e)))
      rw [subtourConstraintUpperRowEval] at hu
      simpa [subtourConstraintRhs] using hu
    constructor
    · intro v
      have hupper :=
        hy ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintDegreeUpperRow G v))
      have hlower :=
        hy ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintDegreeLowerRow G v))
      have hupperEval := subtourConstraintDegreeUpperRowEval G y v
      have hlowerEval := subtourConstraintDegreeLowerRowEval G y v
      have hupperRhs :
          ((subtourConstraintRhs G
              ((Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintDegreeUpperRow G v)) : ℚ) : ℝ) = 2 := by
        simp [subtourConstraintRhs, subtourConstraintDegreeUpperRow]
      have hlowerRhs :
          ((subtourConstraintRhs G
              ((Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintDegreeLowerRow G v)) : ℚ) : ℝ) = -2 := by
        norm_num [subtourConstraintRhs, subtourConstraintDegreeLowerRow]
      -- Combining the upper and lower rows recovers the degree equality.
      linarith
    · intro S hS hcard
      let row : ProperSubtourSet V := ⟨S, hS, hcard⟩
      have hineq :=
        hy ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintCutRow G row))
      have hrow := subtourConstraintCutRowEval G y row
      have hrhs :
          ((subtourConstraintRhs G
              ((Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintCutRow G row)) : ℚ) : ℝ) = -2 := by
        norm_num [subtourConstraintRhs, subtourConstraintCutRow]
      -- The cut row for the packaged proper subset is the desired subtour inequality.
      linarith

/-- Helper for Example 7.23: every defining matrix coefficient has constant-size rational
encoding. -/
private theorem subtourConstraintMatrixEntryEncodingBound
    (G : SimpleGraph V) :
    ∀ i : Fin (subtourConstraintRows G), ∀ j : Fin (Fintype.card G.edgeSet),
      EncodingSize.rational (subtourConstraintMatrix G i j) ≤
        (Polynomial.C 8).eval (Fintype.card G.edgeSet) := by
  intro i j
  let row : SubtourConstraintRow G := (Fintype.equivFin (SubtourConstraintRow G)).symm i
  let e : G.edgeSet := (Fintype.equivFin G.edgeSet).symm j
  -- Every coefficient is one of `-1`, `0`, or `1`.
  match hrow : row with
  | Sum.inl (Sum.inl e₀) =>
      by_cases he : e = e₀
      · norm_num [subtourConstraintMatrix, row, e, hrow, he, EncodingSize.rational]
      · norm_num [subtourConstraintMatrix, row, e, hrow, he, EncodingSize.rational]
  | Sum.inl (Sum.inr e₀) =>
      by_cases he : e = e₀
      · norm_num [subtourConstraintMatrix, row, e, hrow, he, EncodingSize.rational]
      · norm_num [subtourConstraintMatrix, row, e, hrow, he, EncodingSize.rational]
  | Sum.inr (Sum.inl v) =>
      by_cases hinc : (e : Sym2 V) ∈ G.incidenceSet v
      · norm_num [subtourConstraintMatrix, row, e, hrow, hinc, EncodingSize.rational]
      · norm_num [subtourConstraintMatrix, row, e, hrow, hinc, EncodingSize.rational]
  | Sum.inr (Sum.inr (Sum.inl v)) =>
      by_cases hinc : (e : Sym2 V) ∈ G.incidenceSet v
      · norm_num [subtourConstraintMatrix, row, e, hrow, hinc, EncodingSize.rational]
      · norm_num [subtourConstraintMatrix, row, e, hrow, hinc, EncodingSize.rational]
  | Sum.inr (Sum.inr (Sum.inr S)) =>
      by_cases hcut : e ∈ δ[G] (S.1 : Set V)
      · norm_num [subtourConstraintMatrix, row, e, hrow, hcut, EncodingSize.rational]
      · norm_num [subtourConstraintMatrix, row, e, hrow, hcut, EncodingSize.rational]

omit [DecidableEq V] in
/-- Helper for Example 7.23: every right-hand-side entry has constant-size rational encoding. -/
private theorem subtourConstraintRhsEncodingBound
    (G : SimpleGraph V) :
    ∀ i : Fin (subtourConstraintRows G),
      EncodingSize.rational (subtourConstraintRhs G i) ≤
        (Polynomial.C 8).eval (Fintype.card G.edgeSet) := by
  intro i
  let row : SubtourConstraintRow G := (Fintype.equivFin (SubtourConstraintRow G)).symm i
  -- Every right-hand side is one of `0`, `1`, `2`, or `-2`.
  match hrow : row with
  | Sum.inl (Sum.inl e) =>
      norm_num [subtourConstraintRhs, row, hrow, EncodingSize.rational]
  | Sum.inl (Sum.inr e) =>
      norm_num [subtourConstraintRhs, row, hrow, EncodingSize.rational]
  | Sum.inr (Sum.inl v) =>
      norm_num [subtourConstraintRhs, row, hrow, EncodingSize.rational]
      decide
  | Sum.inr (Sum.inr (Sum.inl v)) =>
      norm_num [subtourConstraintRhs, row, hrow, EncodingSize.rational]
      decide
  | Sum.inr (Sum.inr (Sum.inr S)) =>
      norm_num [subtourConstraintRhs, row, hrow, EncodingSize.rational]
      decide

/-- Internal Chapter 7.24 certificate: after reindexing the edge coordinates by `Fin |E(G)|`,
the subtour-elimination system is a finite rational inequality system with constant-size
coefficients. This is used only to feed Theorem 7.26, while the public owner remains
`subtourEliminationPolytope G`. -/
private noncomputable def subtourEliminationPolytope_reindexedWellDescribed
    (G : SimpleGraph V) :
    WellDescribedPolyhedron
      (subtourEliminationPolytopeReindexed G)
      (Fintype.card G.edgeSet) := by
  refine
    { dimension_le_input_length := le_rfl
      rows := subtourConstraintRows G
      matrix := subtourConstraintMatrix G
      rhs := subtourConstraintRhs G
      eq_polyhedron := ?_
      encoding_bound_polynomial := Polynomial.C 8
      matrix_entry_encoding_bound := ?_
      rhs_entry_encoding_bound := ?_ }
  · -- The `Fin`-indexed owner is exactly the explicit rational matrix presentation.
    ext y
    rw [mem_subtourEliminationPolytopeReindexed_iff]
    exact graphEdgeCoordinateReindex_mem_subtourConstraintPresentation_iff G
  · -- The stored matrix coefficients are uniformly bounded by the constant polynomial `8`.
    exact subtourConstraintMatrixEntryEncodingBound G
  · -- The same constant polynomial bounds every right-hand-side entry.
    exact subtourConstraintRhsEncodingBound G

open Subtour723

/-- Edge table of an abstract graph in the coordinates used by this example.
The executable input is the table itself, not a quotient representative or
a proof of representation. See also Subtour723.native for arbitrary numberings. -/
noncomputable def subtourEdgeTable (G : SimpleGraph V) :
    Edges (Fintype.card V) (Fintype.card G.edgeSet) :=
  encode (Fintype.equivFin V) (Fintype.equivFin G.edgeSet)

theorem subtourEliminationPolytope_table (G : SimpleGraph V) :
    subtourEliminationPolytopeReindexed G = poly (subtourEdgeTable G) := by
  ext z
  rw [mem_subtourEliminationPolytopeReindexed_iff,mem_subtourEliminationPolytope_iff,
    subtourEdgeTable,native _ _ _ (encode_represents (Fintype.equivFin V) (Fintype.equivFin G.edgeSet)) z]
  have eq : graphEdgeCoordinateReindex G z =
      fun e => z ((Fintype.equivFin G.edgeSet) e) :=
    funext (graphEdgeCoordinateReindex_apply G z)
  rw [eq]

/-- Example 7.23, separation. One polynomial precedes *all* finite graphs
and queries. The very same program is executable directly on an edge table. -/
theorem subtourEliminationPolytope_hasPolynomialTimeSeparation :
    ∃ π : Polynomial ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) (q : Fin (Fintype.card H.edgeSet) → ℚ),
      FixedQuery.Separates (subtourEliminationPolytopeReindexed H) q
        (Subtour723.separate (subtourEdgeTable H) q).1 ∧
      (Subtour723.separate (subtourEdgeTable H) q).2 ≤ π.eval
        (graphBits (Fintype.card W) (Fintype.card H.edgeSet) + EncodingSize.rationalVector q) := by
  obtain ⟨π,hπ⟩ := Subtour723.uniform
  refine ⟨π,?_⟩
  intro W _ _ H q
  rw [subtourEliminationPolytope_table]
  exact hπ (subtourEdgeTable H) q

/-- The exponential presentation is a description certificate only. Its
coefficient bound is the same constant for every input graph. -/
theorem subtourEliminationPolytope_wellDescribedFamily
    {ι : Type*} {W : ι → Type u} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (H : ∀ i, SimpleGraph (W i)) :
    IsWellDescribedFamily
      (fun i => graphBits (Fintype.card (W i)) (Fintype.card (H i).edgeSet))
      (fun i => Fintype.card (H i).edgeSet)
      (fun i => subtourEliminationPolytopeReindexed (H i)) := by
  apply (isWellDescribedFamily_iff _ _ _).mpr
  refine ⟨Polynomial.C 8,fun i => ?_⟩
  let w := subtourEliminationPolytope_reindexedWellDescribed (H i)
  refine ⟨by dsimp [graphBits]; omega,w.rows,w.matrix,w.rhs,w.eq_polyhedron,?_,?_⟩
  · intro j k
    rw [Polynomial.eval_C]
    exact (subtourConstraintMatrixEntryEncodingBound (H i) j k).trans (by simp)
  · intro j
    rw [Polynomial.eval_C]
    exact (subtourConstraintRhsEncodingBound (H i) j).trans (by simp)

/-- The explicit box makes this family bounded, including empty instances. -/
theorem subtourEliminationPolytope_compact (G : SimpleGraph V) :
    IsCompact (subtourEliminationPolytopeReindexed G) := by
  let w := subtourEliminationPolytope_reindexedWellDescribed G
  have h : subtourEliminationPolytopeReindexed G =
      ⋂ i, {z | FixedQuery.realVec (w.matrix i) ⬝ᵥ z ≤ (w.rhs i : ℝ)} := by
    ext z
    rw [WellDescribedPolyhedron.mem_iff w,Set.mem_iInter]
    rfl
  have hc : IsClosed (subtourEliminationPolytopeReindexed G) := by
    rw [h]
    exact isClosed_iInter fun i => isClosed_le (by unfold dotProduct; fun_prop) continuous_const
  apply isCompact_Icc (a:=0) (b:=fun _ => (1:ℝ)) |>.of_isClosed_subset hc
  rw [subtourEliminationPolytope_table]
  exact fun _ hz => ⟨fun i => (hz.1 i).1,fun i => (hz.1 i).2⟩

/-- For every graph with a vertex, scaling a feasible point by any scalar
greater than one violates a degree equation. Full-dimensional optimization
therefore cannot be applied to the unmodified description. -/
theorem subtourEliminationPolytope_emptyInterior (G : SimpleGraph V) [Nonempty V] :
    interior (subtourEliminationPolytopeReindexed G) = ∅ := by
  rw [subtourEliminationPolytope_table]
  obtain ⟨v⟩ := ‹Nonempty V›
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  let f := fun t : ℝ => t • z
  have hf : Continuous f := continuous_id.smul continuous_const
  have ho : IsOpen (f ⁻¹' interior (poly (subtourEdgeTable G))) := isOpen_interior.preimage hf
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho (1:ℝ)
    (show f 1 ∈ interior (poly (subtourEdgeTable G)) by simpa [f] using hz)
  have hm : 1 + ε/2 ∈ Metric.ball (1:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  have h₁ := (show z ∈ poly (subtourEdgeTable G) from interior_subset hz).2.1 (Fintype.equivFin V v)
  have h₂ := (show f (1+ε/2) ∈ poly (subtourEdgeTable G) from interior_subset (he hm)).2.1
    (Fintype.equivFin V v)
  unfold total at h₁ h₂
  rw [show f (1+ε/2) = (1+ε/2) • z from rfl,dotProduct_smul,smul_eq_mul,h₁] at h₂
  linarith

/-- Compatibility with the old fixed-graph plan interface. The tree can
have exponentially many tests. It is unused in the uniform result above. -/
theorem subtourEliminationPolytope_fixedSeparation (G : SimpleGraph V) :
    HasPolynomialTimeSeparationProblem (subtourEliminationPolytopeReindexed G) :=
  fixed_separation (subtourEliminationPolytope_reindexedWellDescribed G)

/-- Retain the original fixed-graph interface separately from the
uniform executable cost minimizer below. -/
theorem subtourEliminationPolytope_hasPolynomialTimeOptimization
    (G : SimpleGraph V) :
    HasPolynomialTimeOptimizationProblem (subtourEliminationPolytopeReindexed G) :=
  fixed_optimization (subtourEliminationPolytope_reindexedWellDescribed G)

/-- Example 7.23, the optimization direction of (7.21).
For every graph and every rational cost vector the same program returns
either infeasibility or an exact optimal rational vector and its value.
The polynomial precedes all graphs. It includes the oracle, phase-I
penalty, ellipsoid updates, exact recovery and output. -/
theorem subtourEliminationPolytope_hasUniformPolynomialTimeOptimization :
    ∃ π : Polynomial ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) (c : Fin (Fintype.card H.edgeSet) → ℚ),
      Subtour723.MinimumCost (subtourEliminationPolytopeReindexed H) c
        (Subtour723.minimize (subtourEdgeTable H) c).1 ∧
      (Subtour723.minimize (subtourEdgeTable H) c).2 ≤ π.eval
        (graphBits (Fintype.card W) (Fintype.card H.edgeSet) + EncodingSize.rationalVector c) := by
  obtain ⟨π,hπ⟩ := Subtour723.uniform_minimum_cost
  refine ⟨π,?_⟩
  intro W _ _ H c
  rw [subtourEliminationPolytope_table]
  exact hπ (subtourEdgeTable H) c

end Example_7_23
