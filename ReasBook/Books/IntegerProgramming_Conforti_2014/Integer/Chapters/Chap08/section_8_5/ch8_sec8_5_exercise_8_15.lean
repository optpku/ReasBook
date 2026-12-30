/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_1.ch4_sec4_3_1_definition_4_3_1_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12

-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

section Exercise815

universe u v w

variable {V : Type u} {A : Type v} {K : Type w}

/-- An arc-pattern column consists of an arc-opening indicator together with the commodity-usage
indicators on that arc. -/
abbrev ArcPattern (K : Type w) := Bool × (K → Bool)

/-- The opening indicator carried by an arc-pattern column. -/
def arc_pattern_open (q : ArcPattern K) : ℝ :=
  (q.1.toNat : ℝ)

/-- The usage indicator of commodity `k` carried by an arc-pattern column. -/
def arc_pattern_flow (q : ArcPattern K) (k : K) : ℝ :=
  ((q.2 k).toNat : ℝ)

noncomputable local instance network815DecidableVertex : DecidableEq V := Classical.decEq _

/-- The right-hand side of the unit flow-balance equation for commodity `k` at vertex `v`, written
as the source indicator minus the sink indicator. -/
noncomputable def commodity_balance_rhs (source sink : K → V) (k : K) (v : V) : ℝ :=
  open scoped Classical in
  (if v = source k then 1 else 0) - (if v = sink k then 1 else 0)

/-- `commodity_balance_rhs` is the source indicator minus the sink indicator. -/
theorem commodity_balance_rhs_eq_sub
    (source sink : K → V) (k : K) (v : V) :
    commodity_balance_rhs source sink k v =
      (if v = source k then 1 else 0) - (if v = sink k then 1 else 0) := by
  classical
  rfl

section ArcBlock

variable [Fintype K]

noncomputable local instance network815DecidablePattern : DecidableEq (ArcPattern K) := Classical.decEq _
noncomputable local instance network815FinitePattern : Fintype (ArcPattern K) := by
  classical
  infer_instance

/-- The finite family of feasible arc patterns on an arc `a`: every selected commodity requires the
arc to be open, and the total routed demand fits into the arc capacity. -/
noncomputable def arc_block_patterns
    (demand : K → ℝ) (arcCapacity : A → ℝ) (a : A) : Finset (ArcPattern K) :=
  open scoped Classical in
  Finset.univ.filter fun q ↦
    (∀ k, q.2 k = true → q.1 = true) ∧
      ∑ k, demand k * arc_pattern_flow q k ≤ arcCapacity a * arc_pattern_open q

/-- Membership in `arc_block_patterns demand arcCapacity a` is exactly the linkage condition
between `y_a` and the commodity indicators together with the arc-capacity inequality. -/
theorem mem_arc_block_patterns_iff
    (demand : K → ℝ) (arcCapacity : A → ℝ) (a : A) (q : ArcPattern K) :
    q ∈ arc_block_patterns demand arcCapacity a ↔
      (∀ k, q.2 k = true → q.1 = true) ∧
        ∑ k, demand k * arc_pattern_flow q k ≤ arcCapacity a * arc_pattern_open q := by
  classical
  -- Unfold the filtered finset so membership becomes exactly the defining conjunction.
  simp [arc_block_patterns, Finset.mem_filter]

/-- The projected opening value `y_a` induced by the convex combination of arc-pattern columns on
arc `a`. -/
noncomputable def arc_block_open_from_columns
    (demand : K → ℝ) (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ) : A → ℝ :=
  fun a ↦
    Finset.sum (arc_block_patterns demand arcCapacity a) fun q ↦
      arc_pattern_open q * Λ a q

/-- The projected flow value `x_a^k` induced by the convex combination of arc-pattern columns on
arc `a`. -/
noncomputable def arc_block_flow_from_columns
    (demand : K → ℝ) (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ) : K → A → ℝ :=
  fun k a ↦
    Finset.sum (arc_block_patterns demand arcCapacity a) fun q ↦
      arc_pattern_flow q k * Λ a q

variable [Fintype A]

/-- The feasible set of the arc-block Dantzig-Wolfe reformulation: each arc block is a convex
combination of feasible arc patterns, and the projected flows satisfy the original commodity
flow-balance equations. -/
noncomputable def network_design_arc_block_dw_feasible
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ) : Prop :=
  (∀ a q, q ∈ arc_block_patterns demand arcCapacity a → 0 ≤ Λ a q) ∧
    (∀ a, Finset.sum (arc_block_patterns demand arcCapacity a) (fun q ↦ Λ a q) = 1) ∧
      ∀ k v,
        outgoing_flow tail (arc_block_flow_from_columns demand arcCapacity Λ k) v -
            incoming_flow head (arc_block_flow_from_columns demand arcCapacity Λ k) v =
          commodity_balance_rhs source sink k v

/-- The cost contributed by one arc-pattern column on arc `a`. -/
def arc_block_column_cost
    (fixedCost : A → ℝ) (flowCost : K → A → ℝ)
    (a : A) (q : ArcPattern K) : ℝ :=
  fixedCost a * arc_pattern_open q + ∑ k, flowCost k a * arc_pattern_flow q k

/-- The objective value of the arc-block Dantzig-Wolfe reformulation. -/
noncomputable def network_design_arc_block_dw_objective
    (demand : K → ℝ) (arcCapacity : A → ℝ)
    (fixedCost : A → ℝ) (flowCost : K → A → ℝ)
    (Λ : A → ArcPattern K → ℝ) : ℝ :=
  ∑ a,
    Finset.sum (arc_block_patterns demand arcCapacity a) fun q ↦
      arc_block_column_cost fixedCost flowCost a q * Λ a q

/-- Exercise 8.15 (1). Using the block structure indexed by arcs `a ∈ A`, the network-design
Dantzig-Wolfe reformulation has one convexity equation per arc, one nonnegative variable
`Λ_(a,q)` for each feasible arc pattern `q ∈ Q_a`, and the original commodity flow-balance
equations written for the projected variables `x_a^k = ∑_{q ∈ Q_a} q_k Λ_(a,q)`. -/
theorem exercise_8_15_arc_block_dantzig_wolfe_reformulation
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ)
    (h_nonneg : ∀ a q, q ∈ arc_block_patterns demand arcCapacity a → 0 ≤ Λ a q)
    (h_convexity :
      ∀ a, Finset.sum (arc_block_patterns demand arcCapacity a) (fun q ↦ Λ a q) = 1)
    (h_flow_balance : ∀ k v,
      outgoing_flow tail (arc_block_flow_from_columns demand arcCapacity Λ k) v -
          incoming_flow head (arc_block_flow_from_columns demand arcCapacity Λ k) v =
        commodity_balance_rhs source sink k v) :
    network_design_arc_block_dw_feasible tail head source sink demand arcCapacity Λ := by
  -- Package the nonnegativity, convexity, and projected flow-balance data into the feasible set.
  exact ⟨h_nonneg, h_convexity, h_flow_balance⟩

/-- Nonnegativity of the arc-pattern coefficients is one component of
`network_design_arc_block_dw_feasible`. -/
theorem network_design_arc_block_dw_feasible_nonneg
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ)
    (hfeasible : network_design_arc_block_dw_feasible
      tail head source sink demand arcCapacity Λ) :
      ∀ a q, q ∈ arc_block_patterns demand arcCapacity a → 0 ≤ Λ a q := by
  -- Project the nonnegativity component out of the feasible-set conjunction.
  exact hfeasible.1

/-- The convexity equations are one component of `network_design_arc_block_dw_feasible`. -/
theorem network_design_arc_block_dw_feasible_convexity
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ)
    (hfeasible : network_design_arc_block_dw_feasible
      tail head source sink demand arcCapacity Λ) :
      ∀ a, Finset.sum (arc_block_patterns demand arcCapacity a) (fun q ↦ Λ a q) = 1 := by
  -- Project the convexity equations out of the feasible-set conjunction.
  exact hfeasible.2.1

/-- The projected flow-balance equations are one component of
`network_design_arc_block_dw_feasible`. -/
theorem network_design_arc_block_dw_feasible_flow_balance
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ)
    (hfeasible : network_design_arc_block_dw_feasible
      tail head source sink demand arcCapacity Λ) :
      ∀ k v,
        outgoing_flow tail (arc_block_flow_from_columns demand arcCapacity Λ k) v -
            incoming_flow head (arc_block_flow_from_columns demand arcCapacity Λ k) v =
          commodity_balance_rhs source sink k v := by
  -- Project the commodity flow-balance equations out of the feasible-set conjunction.
  exact hfeasible.2.2

end ArcBlock

/-- Bridge from commodity-indexed network data to the Chapter 7 shortest-path owner. -/
def commodity_shortest_path_problem
    (tail head : A → V)
    (source sink : K → V)
    (length : K → A → ℝ)
    (k : K) : ShortestPathLinearProgram V A where
  tail := tail
  head := head
  s := source k
  t := sink k
  length := length k

/-- A directed `(s_k,t_k)`-path for commodity `k`, expressed through the Chapter 7 shortest-path
owner without introducing dummy path-length data into the public surface. -/
def IsCommodityStPath
    (tail head : A → V)
    (source sink : K → V)
    (k : K)
    (p : List A) : Prop :=
  (commodity_shortest_path_problem tail head source sink (fun _ _ ↦ 0) k).IsStPath p

/-- Helper for Exercise 8.15: the directed-walk predicate in `commodity_shortest_path_problem`
depends only on the network and endpoints, not on the length function. -/
private theorem commodityShortestPathIsDirectedWalkFromTo_iff
    (tail head : A → V)
    (source sink : K → V)
    (length : K → A → ℝ)
    (k : K)
    (u v : V)
    (p : List A) :
    ShortestPathLinearProgram.IsDirectedWalkFromTo
        (commodity_shortest_path_problem tail head source sink (fun _ _ ↦ 0) k) u v p ↔
      ShortestPathLinearProgram.IsDirectedWalkFromTo
        (commodity_shortest_path_problem tail head source sink length k) u v p := by
  induction p generalizing u with
  | nil =>
      -- The empty walk only checks the endpoints, so the length field never appears.
      simp [ShortestPathLinearProgram.IsDirectedWalkFromTo]
  | cons a p ih =>
      -- The recursive step advances along `head a`; the induction hypothesis handles the suffix.
      rw [ShortestPathLinearProgram.IsDirectedWalkFromTo,
        ShortestPathLinearProgram.IsDirectedWalkFromTo]
      constructor
      · rintro ⟨hau, htail⟩
        exact ⟨hau, (ih (head a)).1 htail⟩
      · rintro ⟨hau, htail⟩
        exact ⟨hau, (ih (head a)).2 htail⟩

/-- Helper for Exercise 8.15: the visited-vertex list in `commodity_shortest_path_problem`
depends only on the network and starting vertex, not on the length function. -/
private theorem commodityShortestPathWalkVerticesFrom_eq
    (tail head : A → V)
    (source sink : K → V)
    (length : K → A → ℝ)
    (k : K)
    (u : V)
    (p : List A) :
    ShortestPathLinearProgram.walkVerticesFrom
        (commodity_shortest_path_problem tail head source sink (fun _ _ ↦ 0) k) u p =
      ShortestPathLinearProgram.walkVerticesFrom
        (commodity_shortest_path_problem tail head source sink length k) u p := by
  induction p generalizing u with
  | nil =>
      -- The empty walk visits only the starting vertex.
      rfl
  | cons a p ih =>
      -- The suffix walk uses the same `head` map, so the induction hypothesis applies directly.
      simpa [ShortestPathLinearProgram.walkVerticesFrom, commodity_shortest_path_problem]
        using congrArg (List.cons u) (ih (head a))

/-- Directed `(s_k,t_k)`-pathhood depends only on the network and endpoints, not on the arc
lengths used in `commodity_shortest_path_problem`. -/
theorem isCommodityStPath_iff
    (tail head : A → V)
    (source sink : K → V)
    (length : K → A → ℝ)
    (k : K)
    (p : List A) :
    IsCommodityStPath tail head source sink k p ↔
      (commodity_shortest_path_problem tail head source sink length k).IsStPath p := by
  -- Rewrite `IsStPath` into walk and vertex-list data, then transport both parts across the
  -- irrelevant length field using the dedicated helper lemmas.
  rw [IsCommodityStPath, ShortestPathLinearProgram.IsStPath, ShortestPathLinearProgram.IsStWalk,
    ShortestPathLinearProgram.IsStPath, ShortestPathLinearProgram.IsStWalk]
  let P0 : ShortestPathLinearProgram V A :=
    commodity_shortest_path_problem tail head source sink (fun _ _ ↦ 0) k
  let P1 : ShortestPathLinearProgram V A :=
    commodity_shortest_path_problem tail head source sink length k
  have hwalk :
      P0.IsDirectedWalkFromTo P0.s P0.t p ↔ P1.IsDirectedWalkFromTo P1.s P1.t p := by
    simpa [P0, P1, commodity_shortest_path_problem] using
      commodityShortestPathIsDirectedWalkFromTo_iff
        tail head source sink length k (source k) (sink k) p
  have hvertices :
      P0.walkVerticesFrom P0.s p = P1.walkVerticesFrom P1.s p := by
    simpa [P0, P1, commodity_shortest_path_problem] using
      commodityShortestPathWalkVerticesFrom_eq tail head source sink length k (source k) p
  constructor
  · rintro ⟨hwalk₀, hnodup⟩
    exact ⟨hwalk.mp hwalk₀, hvertices ▸ hnodup⟩
  · rintro ⟨hwalk₁, hnodup⟩
    exact ⟨hwalk.mpr hwalk₁, hvertices.symm ▸ hnodup⟩

/-- The family `paths` enumerates all directed commodity paths when membership in `paths k`
is equivalent to `IsCommodityStPath tail head source sink k`. -/
def enumerates_commodity_paths
    (tail head : A → V)
    (source sink : K → V)
    (paths : K → Finset (List A)) : Prop :=
  ∀ k p, p ∈ paths k ↔
    IsCommodityStPath tail head source sink k p

noncomputable local instance network815DecidableArc : DecidableEq A := Classical.decEq _

/-- The canonical characteristic vector of `p.toFinset` records path usage by `0`-`1` arc
entries. -/
@[simp] theorem circuit_characteristic_vector_toFinset_apply (p : List A) (a : A) :
    circuit_characteristic_vector p.toFinset a = if a ∈ p then 1 else 0 := by
  simp [circuit_characteristic_vector_apply]

/-- The amount of commodity `k` sent through arc `a` by the path-column coefficients `Λ`. -/
noncomputable def commodity_path_flow_from_columns
    (paths : K → Finset (List A))
    (Λ : (k : K) → List A → ℝ) : K → A → ℝ :=
  fun k a ↦
    Finset.sum (paths k) fun p ↦
      circuit_characteristic_vector p.toFinset a * Λ k p

section CommodityBlock

variable [Fintype K]

/-- The feasible set of the commodity-block Dantzig-Wolfe reformulation: for each commodity, the
columns are exactly all directed `(s_k,t_k)`-paths, the commodity coefficients form a convex
combination, and the common arc-opening variables satisfy the capacity inequalities. -/
def network_design_commodity_path_dw_feasible
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ) : Prop :=
  enumerates_commodity_paths tail head source sink paths ∧
    (∀ k p, p ∈ paths k → 0 ≤ Λ k p) ∧
      (∀ k, Finset.sum (paths k) (fun p ↦ Λ k p) = 1) ∧
        (∀ a,
          ∑ k, demand k * commodity_path_flow_from_columns paths Λ k a ≤
            arcCapacity a * y a) ∧
          ∀ a, 0 ≤ y a ∧ y a ≤ 1

section

variable [Fintype A]

/-- The objective value of the commodity-path Dantzig-Wolfe reformulation. -/
def network_design_commodity_path_dw_objective
    (paths : K → Finset (List A))
    (fixedCost : A → ℝ)
    (flowCost : K → A → ℝ)
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ) : ℝ :=
  (∑ a, fixedCost a * y a) +
    ∑ k,
      Finset.sum (paths k) fun p ↦
        (p.map (flowCost k)).sum * Λ k p

end

/-- Exercise 8.15 (2). Using the block structure indexed by commodities `k = 1, …, K`, the
network-design Dantzig-Wolfe reformulation has one variable `Λ_(k,p)` for every directed
`(s_k,t_k)`-path `p`, one convexity equation `∑_p Λ_(k,p) = 1` for each commodity, and arc
capacity inequalities in which the path columns are coupled through the common opening variables
`y_a`. -/
theorem exercise_8_15_commodity_block_dantzig_wolfe_reformulation
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (h_paths : enumerates_commodity_paths tail head source sink paths)
    (h_nonneg : ∀ k p, p ∈ paths k → 0 ≤ Λ k p)
    (h_convexity : ∀ k, Finset.sum (paths k) (fun p ↦ Λ k p) = 1)
    (h_capacity : ∀ a,
      ∑ k, demand k * commodity_path_flow_from_columns paths Λ k a ≤ arcCapacity a * y a)
    (h_bounds : ∀ a, 0 ≤ y a ∧ y a ≤ 1) :
    network_design_commodity_path_dw_feasible
        tail head source sink demand arcCapacity paths y Λ := by
  -- Package the path enumeration, convexity data, and shared capacity/bound constraints.
  exact ⟨h_paths, h_nonneg, h_convexity, h_capacity, h_bounds⟩

/-- Path enumeration is one component of `network_design_commodity_path_dw_feasible`. -/
theorem network_design_commodity_path_dw_feasible_paths
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (hfeasible : network_design_commodity_path_dw_feasible
      tail head source sink demand arcCapacity paths y Λ) :
      enumerates_commodity_paths tail head source sink paths := by
  -- Project the path-enumeration component out of the feasible-set conjunction.
  exact hfeasible.1

/-- Nonnegativity of the path-column coefficients is one component of
`network_design_commodity_path_dw_feasible`. -/
theorem network_design_commodity_path_dw_feasible_nonneg
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (hfeasible : network_design_commodity_path_dw_feasible
      tail head source sink demand arcCapacity paths y Λ) :
      ∀ k p, p ∈ paths k → 0 ≤ Λ k p := by
  -- Project the path-column nonnegativity conditions out of the feasible-set conjunction.
  exact hfeasible.2.1

/-- The commodity convexity equations are one component of
`network_design_commodity_path_dw_feasible`. -/
theorem network_design_commodity_path_dw_feasible_convexity
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (hfeasible : network_design_commodity_path_dw_feasible
      tail head source sink demand arcCapacity paths y Λ) :
      ∀ k, Finset.sum (paths k) (fun p ↦ Λ k p) = 1 := by
  -- Project the commodity convexity equations out of the feasible-set conjunction.
  exact hfeasible.2.2.1

/-- The shared arc-capacity inequalities are one component of
`network_design_commodity_path_dw_feasible`. -/
theorem network_design_commodity_path_dw_feasible_capacity
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (hfeasible : network_design_commodity_path_dw_feasible
      tail head source sink demand arcCapacity paths y Λ) :
      ∀ a,
        ∑ k, demand k * commodity_path_flow_from_columns paths Λ k a ≤
          arcCapacity a * y a := by
  -- Project the shared arc-capacity inequalities out of the feasible-set conjunction.
  exact hfeasible.2.2.2.1

/-- Bounds on the opening variables are one component of
`network_design_commodity_path_dw_feasible`. -/
theorem network_design_commodity_path_dw_feasible_bounds
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (hfeasible : network_design_commodity_path_dw_feasible
      tail head source sink demand arcCapacity paths y Λ) :
      ∀ a, 0 ≤ y a ∧ y a ≤ 1 := by
  -- Project the opening-variable bounds out of the feasible-set conjunction.
  exact hfeasible.2.2.2.2

end CommodityBlock

section ArcBlockPricing

variable [Fintype K]

/-- The reduced cost of an arc-pattern column in the arc-block reformulation for the dual
multipliers `π_(k,v)` of the flow-balance equations and `σ_a` of the convexity equation on arc
`a`. -/
def arc_block_pricing_reduced_cost
    (tail head : A → V)
    (fixedCost : A → ℝ)
    (flowCost : K → A → ℝ)
    (pi : K → V → ℝ)
    (sigma : A → ℝ)
    (a : A)
    (q : ArcPattern K) : ℝ :=
  arc_block_column_cost fixedCost flowCost a q -
    sigma a - ∑ k, (pi k (tail a) - pi k (head a)) * arc_pattern_flow q k

/-- An arc-pattern column solves the arc-block pricing problem when it minimizes the reduced cost
over all feasible arc patterns on the chosen arc. -/
def IsOptimalArcBlockPricingColumn
    (tail head : A → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (fixedCost : A → ℝ)
    (flowCost : K → A → ℝ)
    (pi : K → V → ℝ)
    (sigma : A → ℝ)
    (a : A)
    (qStar : ArcPattern K) : Prop :=
  qStar ∈ arc_block_patterns demand arcCapacity a ∧
    ∀ q ∈ arc_block_patterns demand arcCapacity a,
      arc_block_pricing_reduced_cost tail head fixedCost flowCost pi sigma a qStar ≤
        arc_block_pricing_reduced_cost tail head fixedCost flowCost pi sigma a q

/-- Exercise 8.15 (3). For the arc-block reformulation, column generation prices each arc `a`
by solving a 0-1 knapsack-type subproblem over the feasible arc patterns `q ∈ Q_a`, minimizing
the reduced cost `f_a η + ∑_k c_a^k q_k - σ_a - ∑_k (π_(k,tail(a)) - π_(k,head(a))) q_k`. -/
theorem exercise_8_15_arc_block_pricing_problem
    (tail head : A → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (fixedCost : A → ℝ)
    (flowCost : K → A → ℝ)
    (pi : K → V → ℝ)
    (sigma : A → ℝ)
    (a : A)
    (qStar : ArcPattern K) :
    IsOptimalArcBlockPricingColumn
        tail head demand arcCapacity fixedCost flowCost pi sigma a qStar ↔
      qStar ∈ arc_block_patterns demand arcCapacity a ∧
        ∀ q ∈ arc_block_patterns demand arcCapacity a,
          arc_block_pricing_reduced_cost tail head fixedCost flowCost pi sigma a qStar ≤
            arc_block_pricing_reduced_cost tail head fixedCost flowCost pi sigma a q := by
  -- This pricing statement is exactly the defining predicate of `IsOptimalArcBlockPricingColumn`.
  rfl

end ArcBlockPricing

/-- The reduced cost of a commodity-path column in the commodity-block reformulation for the dual
multipliers `μ_a` of the arc-capacity inequalities and `σ_k` of the commodity convexity
equation. -/
def commodity_path_pricing_reduced_cost
    (flowCost : K → A → ℝ)
    (demand : K → ℝ)
    (mu : A → ℝ)
    (sigma : K → ℝ)
    (k : K)
    (p : List A) : ℝ :=
  (p.map fun a ↦ flowCost k a + demand k * mu a).sum - sigma k

/-- The reduced-cost evaluation is the Chapter 7 path length for the reduced arc lengths
`c_a^k + d_k μ_a`, shifted by the commodity convexity multiplier. -/
theorem commodity_path_pricing_reduced_cost_eq_pathLength
    (tail head : A → V)
    (source sink : K → V)
    (flowCost : K → A → ℝ)
    (demand : K → ℝ)
    (mu : A → ℝ)
    (sigma : K → ℝ)
    (k : K)
    (p : List A) :
    commodity_path_pricing_reduced_cost flowCost demand mu sigma k p =
      (commodity_shortest_path_problem tail head source sink
        (fun k a ↦ flowCost k a + demand k * mu a) k).pathLength p - sigma k := by
  rfl

/-- A path column solves the commodity-block pricing problem when it minimizes the reduced cost
over the enumerated `(s_k,t_k)`-paths of commodity `k`. -/
def IsOptimalCommodityPathPricingColumn
    (paths : K → Finset (List A))
    (flowCost : K → A → ℝ)
    (demand : K → ℝ)
    (mu : A → ℝ)
    (sigma : K → ℝ)
    (k : K)
    (pStar : List A) : Prop :=
  pStar ∈ paths k ∧
    ∀ p ∈ paths k,
      commodity_path_pricing_reduced_cost flowCost demand mu sigma k pStar ≤
        commodity_path_pricing_reduced_cost flowCost demand mu sigma k p

/-- `IsOptimalCommodityPathPricingColumn` is exactly reduced-cost optimality over the enumerated
commodity paths. -/
theorem isOptimalCommodityPathPricingColumn_iff
    (paths : K → Finset (List A))
    (flowCost : K → A → ℝ)
    (demand : K → ℝ)
    (mu : A → ℝ)
    (sigma : K → ℝ)
    (k : K)
    (pStar : List A) :
    IsOptimalCommodityPathPricingColumn paths flowCost demand mu sigma k pStar ↔
      pStar ∈ paths k ∧
        ∀ p ∈ paths k,
          commodity_path_pricing_reduced_cost flowCost demand mu sigma k pStar ≤
            commodity_path_pricing_reduced_cost flowCost demand mu sigma k p := by
  rfl

/-- Under a commodity-path enumeration, optimal pricing columns are exactly the shortest
`(s_k,t_k)`-paths for the reduced arc lengths `c_a^k + d_k μ_a`. -/
theorem isOptimalCommodityPathPricingColumn_iff_isShortestStPath
    (tail head : A → V)
    (source sink : K → V)
    (paths : K → Finset (List A))
    (flowCost : K → A → ℝ)
    (demand : K → ℝ)
    (mu : A → ℝ)
    (sigma : K → ℝ)
    (k : K)
    (pStar : List A)
    (h_paths : enumerates_commodity_paths tail head source sink paths) :
    IsOptimalCommodityPathPricingColumn paths flowCost demand mu sigma k pStar ↔
      (commodity_shortest_path_problem tail head source sink
        (fun k a ↦ flowCost k a + demand k * mu a) k).IsShortestStPath pStar := by
  let P :=
    commodity_shortest_path_problem tail head source sink
      (fun k a ↦ flowCost k a + demand k * mu a) k
  constructor
  · intro hoptimal
    rcases hoptimal with ⟨hpStarMem, hminimal⟩
    have hpStarPath : P.IsStPath pStar := by
      -- Transport path membership in the enumerated family to the shortest-path owner.
      exact
        (isCommodityStPath_iff tail head source sink
          (fun k a ↦ flowCost k a + demand k * mu a) k pStar).1
        ((h_paths k pStar).1 hpStarMem)
    refine ⟨hpStarPath, ?_⟩
    intro p hpPath
    have hpMem : p ∈ paths k := by
      -- Convert every competing shortest-path candidate back to the enumerated path family.
      exact (h_paths k p).2
        ((isCommodityStPath_iff tail head source sink
          (fun k a ↦ flowCost k a + demand k * mu a) k p).2 hpPath)
    have hcost := hminimal p hpMem
    -- Rewrite reduced costs as path lengths and cancel the common `sigma k` shift.
    rw [commodity_path_pricing_reduced_cost_eq_pathLength
      tail head source sink flowCost demand mu sigma k pStar,
      commodity_path_pricing_reduced_cost_eq_pathLength
        tail head source sink flowCost demand mu sigma k p] at hcost
    simpa [P] using (sub_le_sub_iff_right (sigma k)).1 hcost
  · intro hshortest
    refine ⟨?_, ?_⟩
    · -- Transport shortest-path feasibility back to membership in the enumerated path family.
      exact (h_paths k pStar).2
        ((isCommodityStPath_iff tail head source sink
          (fun k a ↦ flowCost k a + demand k * mu a) k pStar).2
          hshortest.1)
    · intro p hpMem
      have hpPath : P.IsStPath p := by
        -- Membership in the enumerated family gives a valid directed `(s_k,t_k)`-path.
        exact
          (isCommodityStPath_iff tail head source sink
            (fun k a ↦ flowCost k a + demand k * mu a) k p).1
          ((h_paths k p).1 hpMem)
      have hlength := hshortest.2 p hpPath
      -- Rewrite path lengths back into reduced costs; the constant shift is the same on both sides.
      rw [commodity_path_pricing_reduced_cost_eq_pathLength
        tail head source sink flowCost demand mu sigma k pStar,
        commodity_path_pricing_reduced_cost_eq_pathLength
          tail head source sink flowCost demand mu sigma k p]
      simpa [P] using (sub_le_sub_iff_right (sigma k)).2 hlength

/-- Exercise 8.15 (4). For the commodity-block reformulation, column generation prices each
commodity `k` by solving a shortest-path-type problem over all directed `(s_k,t_k)`-paths,
minimizing the reduced cost `∑_{a ∈ p} (c_a^k + d_k μ_a) - σ_k`. -/
theorem exercise_8_15_commodity_block_pricing_problem
    (tail head : A → V)
    (source sink : K → V)
    (paths : K → Finset (List A))
    (flowCost : K → A → ℝ)
    (demand : K → ℝ)
    (mu : A → ℝ)
    (sigma : K → ℝ)
    (k : K)
    (pStar : List A)
    (h_paths : enumerates_commodity_paths tail head source sink paths) :
    IsOptimalCommodityPathPricingColumn paths flowCost demand mu sigma k pStar ↔
      (commodity_shortest_path_problem tail head source sink
        (fun k a ↦ flowCost k a + demand k * mu a) k).IsShortestStPath pStar := by
  exact isOptimalCommodityPathPricingColumn_iff_isShortestStPath
    tail head source sink paths flowCost demand mu sigma k pStar h_paths

end Exercise815

/- Section 2.10.2 uses continuous, splittable flows, binary openings and
fixed costs only. The binary arc patterns above are not its arc columns. -/
noncomputable section
namespace Network815

open ShortestPathLinearProgram

variable {V A K : Type*} [Fintype V] [Fintype A] [Fintype K]
    (P : ShortestPathLinearProgram V A)

open scoped Classical

/-- Flow balance tested against all vertex potentials. -/
def balance (x : A → ℝ) (d : ℝ) : Prop :=
  ∀ φ : V → ℝ, ∑ a, x a * (φ (P.tail a) - φ (P.head a)) = d * (φ P.s - φ P.t)

lemma balance_iff (x : A → ℝ) (d : ℝ) :
    balance P x d ↔ ∀ v, outgoing_flow P.tail x v - incoming_flow P.head x v =
      d * ((if P.s = v then 1 else 0) - (if P.t = v then 1 else 0)) := by
  constructor
  · intro h v
    simpa [outgoing_flow,incoming_flow,mul_sub,Finset.sum_sub_distrib,Finset.sum_filter]
      using h (fun u => if u = v then 1 else 0)
  · intro h φ
    have hm (f : A → V) :
        ∑ v, (∑ a ∈ Finset.univ.filter (fun a => f a = v), x a) * φ v =
          ∑ a, x a * φ (f a) := by
      simp only [Finset.sum_filter,Finset.sum_mul]
      rw [Finset.sum_comm]
      simp
    have hh := congrArg (fun z : V → ℝ => ∑ v, z v * φ v) (funext h)
    simpa [outgoing_flow,incoming_flow,sub_mul,mul_sub,Finset.sum_sub_distrib,hm] using hh

def reaches (x : A → ℝ) (u : V) : Prop :=
  ∃ p, P.IsDirectedWalkFromTo u P.t p ∧ (P.walkVerticesFrom u p).Nodup ∧
    ∀ a ∈ p, 0 < x a

omit [Fintype V] [Fintype A] in
lemma reaches_suffix {x : A → ℝ} {p : List A} {u v : V}
    (hw : P.IsDirectedWalkFromTo u P.t p) (hn : (P.walkVerticesFrom u p).Nodup)
    (hx : ∀ a ∈ p, 0 < x a) (hv : v ∈ P.walkVerticesFrom u p) :
    reaches P x v := by
  induction p generalizing u with
  | nil =>
    simp [walkVerticesFrom] at hv
    exact hv.symm ▸ (show reaches P x u from ⟨[],hw,hn,hx⟩)
  | cons a p ih =>
    rw [walkVerticesFrom,List.mem_cons] at hv
    rcases hv with rfl|hv
    · exact ⟨_,hw,hn,hx⟩
    · rw [IsDirectedWalkFromTo] at hw
      rw [walkVerticesFrom,List.nodup_cons] at hn
      exact ih hw.2 hn.2 (fun b hb => hx b (List.mem_cons_of_mem _ hb)) hv

omit [Fintype V] in
lemma reaches_source {x : A → ℝ} {d : ℝ} (hx : 0 ≤ x) (hb : balance P x d)
    (hd : 0 < d) : reaches P x P.s := by
  by_contra hs
  have ht : reaches P x P.t := ⟨[],by simp [IsDirectedWalkFromTo,walkVerticesFrom]⟩
  have hc (a : A) (ha : 0 < x a) (h : reaches P x (P.head a)) :
      reaches P x (P.tail a) := by
    obtain ⟨p,hw,hn,hx⟩ := h
    by_cases hm : P.tail a ∈ P.walkVerticesFrom (P.head a) p
    · exact reaches_suffix P hw hn hx hm
    · exact ⟨a::p, by rw [IsDirectedWalkFromTo]; exact ⟨rfl,hw⟩,
        by rw [walkVerticesFrom,List.nodup_cons]; exact ⟨hm,hn⟩,
        by simpa [ha] using hx⟩
  let φ := fun v => if reaches P x v then (1:ℝ) else 0
  have h : 0 ≤ ∑ a, x a * (φ (P.tail a) - φ (P.head a)) := by
    apply Finset.sum_nonneg
    intro a _
    rcases (show 0 ≤ x a from hx a).eq_or_lt with h|h
    · rw [← h,zero_mul]
    · apply mul_nonneg h.le
      by_cases hh : reaches P x (P.head a)
      · simp [φ,hh,hc a h hh]
      · simp [φ,hh]
        split <;> norm_num
  rw [hb] at h
  simp [φ,hs,ht] at h
  exact (not_le.mpr hd) h

omit [Fintype V] [Fintype A] in
lemma tail_mem {u : V} {p : List A} {a : A}
    (hw : P.IsDirectedWalkFromTo u P.t p) (ha : a ∈ p) :
    P.tail a ∈ P.walkVerticesFrom u p := by
  induction p generalizing u with
  | nil => simp at ha
  | cons b p ih =>
    rw [IsDirectedWalkFromTo] at hw
    rw [walkVerticesFrom,List.mem_cons]
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Or.inl hw.1
    · exact Or.inr (ih hw.2 ha)

/- The arc-incidence vector of a simple path has unit balance. -/
omit [Fintype V] [Fintype A] in
lemma telescope {u : V} {p : List A} (hw : P.IsDirectedWalkFromTo u P.t p)
    (hn : (P.walkVerticesFrom u p).Nodup) (φ : V → ℝ) :
    ∑ a ∈ p.toFinset, (φ (P.tail a) - φ (P.head a)) = φ u - φ P.t := by
  induction p generalizing u with
  | nil => rw [IsDirectedWalkFromTo] at hw; simp [hw]
  | cons a p ih =>
    rw [IsDirectedWalkFromTo] at hw
    rw [walkVerticesFrom,List.nodup_cons] at hn
    have ha : a ∉ p.toFinset := by
      intro h
      exact hn.1 (hw.1 ▸ tail_mem P hw.2 (List.mem_toFinset.mp h))
    rw [List.toFinset_cons,Finset.sum_insert ha,ih hw.2 hn.2,hw.1]
    ring

theorem paths_finite : {p | P.IsStPath p}.Finite := by
  refine (List.finite_length_le A (Fintype.card V)).subset ?_
  rintro p ⟨_,hn⟩
  have h : (P.walkVerticesFrom P.s p).length ≤ Fintype.card V :=
    List.Nodup.length_le_card hn
  have hl (l : List A) (v : V) : (P.walkVerticesFrom v l).length = l.length+1 := by
    induction l generalizing v <;> simp_all [walkVerticesFrom]
  rw [hl] at h
  exact Nat.le_of_succ_le h

def paths := (paths_finite P).toFinset

@[simp] lemma mem_paths {p : List A} : p ∈ paths P ↔ P.IsStPath p :=
  Set.Finite.mem_toFinset _

def load (w : List A → ℝ) (a : A) :=
  ∑ p ∈ paths P, if a ∈ p then w p else 0

lemma load_balance (w : List A → ℝ) :
    balance P (load P w) (∑ p ∈ paths P, w p) := by
  intro φ
  simp only [load,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hw,hn⟩ := (mem_paths P).mp hp
  have h := telescope P (u := P.s) hw hn φ
  rw [← h, Finset.mul_sum]
  simp [ite_mul, ← Finset.sum_filter]

  congr 1
  ext
  simp

lemma load_add (p : List A) (hp : p ∈ paths P) (w : List A → ℝ) (u : ℝ) (a : A) :
    load P (fun q => w q + if q = p then u else 0) a =
    load P w a + if a ∈ p then u else 0 := by
  unfold load
  have h (q : List A) :
      (if a ∈ q then w q + if q = p then u else 0 else 0) =
      (if a ∈ q then w q else 0) + (if q = p then (if a ∈ p then u else 0) else 0) := by
    by_cases h : q = p <;> by_cases ha : a ∈ p <;> simp [h,ha]
  simp only [h,Finset.sum_add_distrib]
  simp [hp]

def supportSize (x : A → ℝ) := (Finset.univ.filter fun a => 0 < x a).card

/-- Peel off a positive simple path. The remaining circulation, if any,
is discarded, so the constructed path loads never exceed the original flow. -/
theorem decompose {x : A → ℝ} {d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hb : balance P x d) :
    ∃ w : List A → ℝ, 0 ≤ w ∧ ∑ p ∈ paths P, w p = d ∧ load P w ≤ x := by
  suffices aux : ∀ n : ℕ, ∀ (y : A → ℝ) (r : ℝ), supportSize y ≤ n →
      0 ≤ y → 0 ≤ r → balance P y r →
      ∃ w : List A → ℝ, 0 ≤ w ∧ ∑ p ∈ paths P, w p = r ∧ load P w ≤ y from
    aux _ x d le_rfl hx hd hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y r hn hy hr hh
    rcases hr.eq_or_lt with rfl|hpos
    · exact ⟨0,le_rfl,by simp,by intro a; simpa [load] using hy a⟩
    obtain ⟨p,hw,hnd,hp⟩ := reaches_source P hy hh hpos
    have hpath : p ∈ paths P := (mem_paths P).mpr ⟨hw,hnd⟩
    let costs := insert r (p.toFinset.image y)
    have hnz : costs.Nonempty := ⟨r,Finset.mem_insert_self _ _⟩
    let u := costs.min' hnz
    have hu : u ∈ costs := Finset.min'_mem _ hnz
    have hsmall : u ≤ r := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hu' : 0 < u := by
      rcases Finset.mem_insert.mp hu with h|h
      · exact h.symm ▸ hpos
      · obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
        exact he ▸ hp a (List.mem_toFinset.mp ha)
    let z := fun a => y a - if a ∈ p then u else 0
    have hz : 0 ≤ z := by
      intro a
      apply sub_nonneg.mpr
      split
      · next ha => exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem y (List.mem_toFinset.mpr ha)))
      · exact hy a
    have hrest : ∃ w : List A → ℝ, 0 ≤ w ∧ ∑ q ∈ paths P, w q = r-u ∧ load P w ≤ z := by
      rcases Finset.mem_insert.mp hu with h|h
      · exact ⟨0,le_rfl,by simp [h],by intro a; simpa [load] using hz a⟩
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
      have hlt : supportSize z < supportSize y := by
        apply Finset.card_lt_card
        constructor
        · intro b hm
          have ht := (Finset.mem_filter.mp hm).2
          simp only [z] at ht
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
          split at ht <;> linarith
        · intro hsub
          have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp _ (List.mem_toFinset.mp ha)⟩)
          simp [z,List.mem_toFinset.mp ha,he] at hmem
      refine ih _ (hlt.trans_le hn) z _ le_rfl hz (sub_nonneg.mpr hsmall) ?_
      intro φ
      have hi : ∑ a, (if a ∈ p then u else 0) * (φ (P.tail a) - φ (P.head a)) =
          u * (φ P.s - φ P.t) := by
        rw [← telescope P hw hnd φ,Finset.mul_sum]
        simp [ite_mul,← Finset.sum_filter]
        congr 1
        ext
        simp
      simp only [z,sub_mul,Finset.sum_sub_distrib,hh φ,hi]
    obtain ⟨w,hw0,hws,hwl⟩ := hrest
    refine ⟨fun q => w q + if q = p then u else 0,?_,?_,?_⟩
    · intro q
      exact add_nonneg (hw0 q) (by split <;> [exact hu'.le; exact le_rfl])
    · rw [Finset.sum_add_distrib,hws]
      simp [hpath]
    · intro a
      rw [load_add P p hpath]
      exact le_sub_iff_add_le.mp (hwl a)

variable (tail head : A → V) (s t : K → V) (d : K → ℝ) (cap : A → ℝ)

def network (k : K) : ShortestPathLinearProgram V A := ⟨tail,head,s k,t k,fun _ => 0⟩

/-- The projected design problem in Section 2.10.2. Opening x is binary.
For each fixed x the cost is ∑ a, f a * x a, independent of the routing. -/
def design (x : A → ℝ) : Prop :=
  (∀ a, x a = 0 ∨ x a = 1) ∧ ∃ y : K → A → ℝ, 0 ≤ y ∧
    (∀ k, balance (network tail head s t k) (y k) (d k)) ∧
    ∀ a, ∑ k, y k a ≤ cap a * x a

/-- Commodity columns carry flow amounts, not binary assignments. -/
def pathMaster (x : A → ℝ) : Prop :=
  (∀ a, x a = 0 ∨ x a = 1) ∧ ∃ w : K → List A → ℝ, 0 ≤ w ∧
    (∀ k, ∑ p ∈ paths (network tail head s t k), w k p = d k) ∧
    ∀ a, ∑ k, load (network tail head s t k) (w k) a ≤ cap a * x a

theorem path_reformulation (hd : 0 ≤ d) (x : A → ℝ) :
    design tail head s t d cap x ↔ pathMaster tail head s t d cap x := by
  constructor
  · rintro ⟨hx,y,hy,hb,hc⟩
    choose w hw hs hl using fun k => decompose _ (hy k) (hd k) (hb k)
    exact ⟨hx,w,hw,hs,fun a =>
      (Finset.sum_le_sum (fun k _ => hl k a)).trans (hc a)⟩
  · rintro ⟨hx,w,hw,hs,hc⟩
    refine ⟨hx,fun k => load (network tail head s t k) (w k),?_,?_,hc⟩
    · intro k a
      apply Finset.sum_nonneg
      intro p _
      split
      · exact hw k p
      · exact le_rfl
    · intro k
      rw [← hs k]
      exact load_balance _ _

/-- Arc columns are closed, open and idle, or open at full capacity for a
single commodity. The omitted two weights are 1-x and x-∑ w respectively. -/
def arcMaster (x : A → ℝ) : Prop :=
  (∀ a, x a = 0 ∨ x a = 1) ∧ ∃ w : K → A → ℝ, 0 ≤ w ∧
    (∀ a, ∑ k, w k a ≤ x a) ∧
    ∀ k, balance (network tail head s t k) (fun a => cap a * w k a) (d k)

omit [Fintype V] in
theorem arc_reformulation (hc : 0 ≤ cap) (x : A → ℝ) :
    design tail head s t d cap x ↔ arcMaster tail head s t d cap x := by
  constructor
  · rintro ⟨hx,y,hy,hb,hcap⟩
    refine ⟨hx,fun k a => y k a / cap a,fun k a => div_nonneg (hy k a) (hc a),?_,?_⟩
    · intro a
      rcases (show 0 ≤ cap a from hc a).eq_or_lt with h|h
      · simp [← h]
        rcases hx a with he|he <;> simp [he]
      · rw [← Finset.sum_div]
        exact (div_le_iff₀ h).mpr (by rw [mul_comm]; exact hcap a)
    · intro k
      have he : (fun a => cap a * (y k a / cap a)) = y k := by
        funext a
        by_cases h : cap a = 0
        · have hle := (Finset.single_le_sum (f := fun j => y j a)
            (fun j _ => hy j a) (Finset.mem_univ k)).trans (hcap a)
          rw [h,zero_mul] at hle
          exact (by rw [h,zero_mul]; exact le_antisymm (hy k a) hle)
        · exact mul_div_cancel₀ _ h
      rw [he]
      exact hb k
  · rintro ⟨hx,w,hw,hs,hb⟩
    refine ⟨hx,fun k a => cap a * w k a,fun k a => mul_nonneg (hc a) (hw k a),hb,?_⟩
    intro a
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs a) (hc a)

/-- Both projections have exactly the original achievable fixed costs. -/
theorem same_costs (hd : 0 ≤ d) (hc : 0 ≤ cap) (f : A → ℝ) :
    let cost := fun x : A → ℝ => ∑ a, f a * x a
    cost '' {x | design tail head s t d cap x} = cost '' {x | arcMaster tail head s t d cap x} ∧
    cost '' {x | design tail head s t d cap x} = cost '' {x | pathMaster tail head s t d cap x} := by
  simp only [← arc_reformulation tail head s t d cap hc, ← path_reformulation tail head s t d cap hd,
    eq_self, and_self]

/- Arc pricing with reduced opening charge F and reduced unit charges r.
It suffices to compare the closed, idle, and single-commodity columns. -/
omit [Fintype A] [Fintype V] in
theorem arc_pricing (F C L : ℝ) (r : K → ℝ) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ w : K → ℝ, 0 ≤ w → (∑ k, w k) ≤ x →
       L ≤ F*x + ∑ k, C * r k * w k) ↔
    L ≤ 0 ∧ L ≤ F ∧ ∀ k, L ≤ F + C * r k := by
  classical
  constructor
  · intro h
    refine ⟨by simpa using h 0 le_rfl zero_le_one 0 le_rfl (by simp),
      by simpa using h 1 zero_le_one le_rfl 0 le_rfl (by simp),fun k => ?_⟩
    simpa using h 1 zero_le_one le_rfl (fun i => if i = k then 1 else 0)
      (by intro i; dsimp; split <;> norm_num) (by simp)
  · rintro ⟨hz,hf,hk⟩ x _ hx w hw hs
    have h1 := mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hx)
    have h2 := mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hs)
    have h3 := Finset.sum_le_sum (s := Finset.univ)
      (fun k _ => mul_le_mul_of_nonneg_right (hk k) (hw k))
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    linarith

/- Path pricing for one unit of flow. Capacity prices are arc lengths. -/
omit [Fintype K] in
theorem path_pricing (μ : A → ℝ) (σ : K → ℝ) (k : K) (p : List A) :
    IsOptimalCommodityPathPricingColumn (fun j => paths (network tail head s t j))
      (fun _ _ => 0) (fun _ => 1) μ σ k p ↔
      (commodity_shortest_path_problem tail head s t (fun _ => μ) k).IsShortestStPath p := by
  simpa using exercise_8_15_commodity_block_pricing_problem tail head s t
    (fun j => paths (network tail head s t j)) (fun _ _ => 0) (fun _ => 1) μ σ k p
    (fun j q => mem_paths (network tail head s t j))

end Network815
end
