/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import ReasLib.Optimization.LinearProgramming.ShortestPath
public import ReasLib.Optimization.NetworkFlow

/-!
# Dantzig–Wolfe formulations for fixed-charge multicommodity network design

The arc-block formulation takes convex combinations of binary opening and
commodity-use patterns that respect each arc's capacity. Flow conservation
couples the resulting arc blocks, and pricing minimizes reduced cost over
the feasible patterns in a binary knapsack-type problem.

The commodity-block formulation takes convex combinations of source-to-sink
paths for each commodity, with shared capacity constraints linked to the arc
openings. Its reduced path cost is a sum of adjusted arc lengths plus a
constant, so pricing reduces to a shortest-path problem.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 8.5.
-/

public section

open scoped BigOperators

namespace FixedChargeMulticommodityNetworkDesign.DantzigWolfe

universe u v w

variable {V : Type u} {A : Type v} {K : Type w}

/-- An arc-pattern column consists of an arc-opening indicator together with the commodity-usage
indicators on that arc. -/
abbrev ArcPattern (K : Type w) := Bool × (K → Bool)

/-- The opening indicator carried by an arc-pattern column. -/
@[expose]
def ArcPattern.openValue (q : ArcPattern K) : ℝ :=
  (q.1.toNat : ℝ)

/-- The usage indicator of commodity `k` carried by an arc-pattern column. -/
@[expose]
def ArcPattern.flowValue (q : ArcPattern K) (k : K) : ℝ :=
  ((q.2 k).toNat : ℝ)

/-- The right-hand side of the unit flow-balance equation for commodity `k` at vertex `v`, written
as the source indicator minus the sink indicator. -/
@[expose]
noncomputable def commodityBalanceRhs (source sink : K → V) (k : K) (v : V) : ℝ :=
  open scoped Classical in
  (if v = source k then 1 else 0) - (if v = sink k then 1 else 0)

open scoped Classical in
/-- `commodityBalanceRhs` is the source indicator minus the sink indicator. -/
theorem commodityBalanceRhs_eq_sub
    (source sink : K → V) (k : K) (v : V) :
    commodityBalanceRhs source sink k v =
      (if v = source k then 1 else 0) - (if v = sink k then 1 else 0) := by
  classical
  rfl

section ArcBlock

variable [Fintype K]

/-- The finite family of feasible arc patterns on an arc `a`: every selected commodity requires the
arc to be open, and the total routed demand fits into the arc capacity. -/
@[expose]
noncomputable def arcPatterns
    (demand : K → ℝ) (arcCapacity : A → ℝ) (a : A) : Finset (ArcPattern K) :=
  open scoped Classical in
  (@Finset.univ (ArcPattern K) (by classical infer_instance)).filter fun q ↦
    (∀ k, q.2 k = true → q.1 = true) ∧
      ∑ k, demand k * ArcPattern.flowValue q k ≤ arcCapacity a * ArcPattern.openValue q

/-- Membership in `arcPatterns demand arcCapacity a` is exactly the linkage condition
between `y_a` and the commodity indicators together with the arc-capacity inequality. -/
theorem mem_arcPatterns_iff
    (demand : K → ℝ) (arcCapacity : A → ℝ) (a : A) (q : ArcPattern K) :
    q ∈ arcPatterns demand arcCapacity a ↔
      (∀ k, q.2 k = true → q.1 = true) ∧
        ∑ k, demand k * ArcPattern.flowValue q k ≤ arcCapacity a * ArcPattern.openValue q := by
  classical
  -- Unfold the filtered finset so membership becomes exactly the defining conjunction.
  simp [arcPatterns, Finset.mem_filter]

/-- The projected opening value `y_a` induced by the convex combination of arc-pattern columns on
arc `a`. -/
@[expose]
noncomputable def arcBlockOpening
    (demand : K → ℝ) (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ) : A → ℝ :=
  fun a ↦
    Finset.sum (arcPatterns demand arcCapacity a) fun q ↦
      ArcPattern.openValue q * Λ a q

/-- The projected flow value `x_a^k` induced by the convex combination of arc-pattern columns on
arc `a`. -/
@[expose]
noncomputable def arcBlockFlow
    (demand : K → ℝ) (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ) : K → A → ℝ :=
  fun k a ↦
    Finset.sum (arcPatterns demand arcCapacity a) fun q ↦
      ArcPattern.flowValue q k * Λ a q

variable [Fintype A]

/-- The feasible set of the arc-block Dantzig-Wolfe reformulation: each arc block is a convex
combination of feasible arc patterns, and the projected flows satisfy the original commodity
flow-balance equations. -/
@[expose]
noncomputable def ArcBlockFeasible
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ) : Prop :=
  (∀ a q, q ∈ arcPatterns demand arcCapacity a → 0 ≤ Λ a q) ∧
    (∀ a, Finset.sum (arcPatterns demand arcCapacity a) (fun q ↦ Λ a q) = 1) ∧
      ∀ k v,
        NetworkFlow.outgoing tail (arcBlockFlow demand arcCapacity Λ k) v -
            NetworkFlow.incoming head (arcBlockFlow demand arcCapacity Λ k) v =
          commodityBalanceRhs source sink k v

/-- The cost contributed by one arc-pattern column on arc `a`. -/
@[expose]
def arcColumnCost
    (fixedCost : A → ℝ) (flowCost : K → A → ℝ)
    (a : A) (q : ArcPattern K) : ℝ :=
  fixedCost a * ArcPattern.openValue q + ∑ k, flowCost k a * ArcPattern.flowValue q k

/-- The objective value of the arc-block Dantzig-Wolfe reformulation. -/
@[expose]
noncomputable def arcBlockObjective
    (demand : K → ℝ) (arcCapacity : A → ℝ)
    (fixedCost : A → ℝ) (flowCost : K → A → ℝ)
    (Λ : A → ArcPattern K → ℝ) : ℝ :=
  ∑ a,
    Finset.sum (arcPatterns demand arcCapacity a) fun q ↦
      arcColumnCost fixedCost flowCost a q * Λ a q

/-- Arc-block coefficients are feasible if they are nonnegative on every feasible arc pattern,
sum to one on each arc, and yield projected flows satisfying unit commodity balance. -/
theorem ArcBlockFeasible.of_constraints
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ)
    (h_nonneg : ∀ a q, q ∈ arcPatterns demand arcCapacity a → 0 ≤ Λ a q)
    (h_convexity :
      ∀ a, Finset.sum (arcPatterns demand arcCapacity a) (fun q ↦ Λ a q) = 1)
    (h_flow_balance : ∀ k v,
      NetworkFlow.outgoing tail (arcBlockFlow demand arcCapacity Λ k) v -
          NetworkFlow.incoming head (arcBlockFlow demand arcCapacity Λ k) v =
        commodityBalanceRhs source sink k v) :
    ArcBlockFeasible tail head source sink demand arcCapacity Λ := by
  -- Package the nonnegativity, convexity, and projected flow-balance data into the feasible set.
  exact ⟨h_nonneg, h_convexity, h_flow_balance⟩

/-- Nonnegativity of the arc-pattern coefficients is one component of
`ArcBlockFeasible`. -/
theorem ArcBlockFeasible.nonneg
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ)
    (hfeasible : ArcBlockFeasible
      tail head source sink demand arcCapacity Λ) :
      ∀ a q, q ∈ arcPatterns demand arcCapacity a → 0 ≤ Λ a q := by
  -- Project the nonnegativity component out of the feasible-set conjunction.
  exact hfeasible.1

/-- The convexity equations are one component of `ArcBlockFeasible`. -/
theorem ArcBlockFeasible.convexity
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ)
    (hfeasible : ArcBlockFeasible
      tail head source sink demand arcCapacity Λ) :
      ∀ a, Finset.sum (arcPatterns demand arcCapacity a) (fun q ↦ Λ a q) = 1 := by
  -- Project the convexity equations out of the feasible-set conjunction.
  exact hfeasible.2.1

/-- The projected flow-balance equations are one component of
`ArcBlockFeasible`. -/
theorem ArcBlockFeasible.flow_balance
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (Λ : A → ArcPattern K → ℝ)
    (hfeasible : ArcBlockFeasible
      tail head source sink demand arcCapacity Λ) :
      ∀ k v,
        NetworkFlow.outgoing tail (arcBlockFlow demand arcCapacity Λ k) v -
            NetworkFlow.incoming head (arcBlockFlow demand arcCapacity Λ k) v =
          commodityBalanceRhs source sink k v := by
  -- Project the commodity flow-balance equations out of the feasible-set conjunction.
  exact hfeasible.2.2

end ArcBlock

/-- The shortest-path linear program with the given arc endpoints and the terminals and arc
lengths of commodity `k`. -/
@[expose]
def commodityShortestPathProblem
    (tail head : A → V)
    (source sink : K → V)
    (length : K → A → ℝ)
    (k : K) : ShortestPathLinearProgram V A where
  tail := tail
  head := head
  s := source k
  t := sink k
  length := length k

/-- The arc list `p` is a simple directed path from the source of commodity `k` to its sink. -/
@[expose]
def IsCommodityStPath
    (tail head : A → V)
    (source sink : K → V)
    (k : K)
    (p : List A) : Prop :=
  (commodityShortestPathProblem tail head source sink (fun _ _ ↦ 0) k).IsStPath p

/-- Changing the arc lengths from zero to the lengths of commodity `k` preserves directed walks
between any two vertices. -/
private theorem commodityShortestPathIsDirectedWalkFromTo_iff
    (tail head : A → V)
    (source sink : K → V)
    (length : K → A → ℝ)
    (k : K)
    (u v : V)
    (p : List A) :
    ShortestPathLinearProgram.IsDirectedWalkFromTo
        (commodityShortestPathProblem tail head source sink (fun _ _ ↦ 0) k) u v p ↔
      ShortestPathLinearProgram.IsDirectedWalkFromTo
        (commodityShortestPathProblem tail head source sink length k) u v p := by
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

/-- Changing the arc lengths from zero to the lengths of commodity `k` preserves the list of
vertices visited from a given starting vertex. -/
private theorem commodityShortestPathWalkVerticesFrom_eq
    (tail head : A → V)
    (source sink : K → V)
    (length : K → A → ℝ)
    (k : K)
    (u : V)
    (p : List A) :
    ShortestPathLinearProgram.walkVerticesFrom
        (commodityShortestPathProblem tail head source sink (fun _ _ ↦ 0) k) u p =
      ShortestPathLinearProgram.walkVerticesFrom
        (commodityShortestPathProblem tail head source sink length k) u p := by
  induction p generalizing u with
  | nil =>
      -- The empty walk visits only the starting vertex.
      rfl
  | cons a p ih =>
      -- The suffix walk uses the same `head` map, so the induction hypothesis applies directly.
      simpa [ShortestPathLinearProgram.walkVerticesFrom, commodityShortestPathProblem]
        using congrArg (List.cons u) (ih (head a))

/-- Directed `(s_k,t_k)`-pathhood depends only on the network and endpoints, not on the arc
lengths used in `commodityShortestPathProblem`. -/
theorem isCommodityStPath_iff
    (tail head : A → V)
    (source sink : K → V)
    (length : K → A → ℝ)
    (k : K)
    (p : List A) :
    IsCommodityStPath tail head source sink k p ↔
      (commodityShortestPathProblem tail head source sink length k).IsStPath p := by
  -- Rewrite `IsStPath` into walk and vertex-list data, then transport both parts across the
  -- irrelevant length field using the dedicated helper lemmas.
  rw [IsCommodityStPath, ShortestPathLinearProgram.IsStPath, ShortestPathLinearProgram.IsStWalk,
    ShortestPathLinearProgram.IsStPath, ShortestPathLinearProgram.IsStWalk]
  let P0 : ShortestPathLinearProgram V A :=
    commodityShortestPathProblem tail head source sink (fun _ _ ↦ 0) k
  let P1 : ShortestPathLinearProgram V A :=
    commodityShortestPathProblem tail head source sink length k
  have hwalk :
      P0.IsDirectedWalkFromTo P0.s P0.t p ↔ P1.IsDirectedWalkFromTo P1.s P1.t p := by
    simpa [P0, P1, commodityShortestPathProblem] using
      commodityShortestPathIsDirectedWalkFromTo_iff
        tail head source sink length k (source k) (sink k) p
  have hvertices :
      P0.walkVerticesFrom P0.s p = P1.walkVerticesFrom P1.s p := by
    simpa [P0, P1, commodityShortestPathProblem] using
      commodityShortestPathWalkVerticesFrom_eq tail head source sink length k (source k) p
  constructor
  · rintro ⟨hwalk₀, hnodup⟩
    exact ⟨hwalk.mp hwalk₀, hvertices ▸ hnodup⟩
  · rintro ⟨hwalk₁, hnodup⟩
    exact ⟨hwalk.mpr hwalk₁, hvertices.symm ▸ hnodup⟩

/-- The family `paths` enumerates all directed commodity paths when membership in `paths k`
is equivalent to `IsCommodityStPath tail head source sink k`. -/
@[expose]
def EnumeratesCommodityPaths
    (tail head : A → V)
    (source sink : K → V)
    (paths : K → Finset (List A)) : Prop :=
  ∀ k p, p ∈ paths k ↔
    IsCommodityStPath tail head source sink k p

/-- The amount of commodity `k` sent through arc `a` by the path-column coefficients `Λ`. -/
@[expose]
noncomputable def commodityPathFlow
    (paths : K → Finset (List A))
    (Λ : (k : K) → List A → ℝ) : K → A → ℝ :=
  open scoped Classical in
  fun k a ↦
    Finset.sum (paths k) fun p ↦
      NetworkFlow.circuitCharacteristicVector p.toFinset a * Λ k p

section CommodityBlock

variable [Fintype K]

/-- The feasible set of the commodity-block Dantzig-Wolfe reformulation: for each commodity, the
columns are exactly all directed `(s_k,t_k)`-paths, the commodity coefficients form a convex
combination, and the common arc-opening variables satisfy the capacity inequalities. -/
@[expose]
def CommodityPathFeasible
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ) : Prop :=
  EnumeratesCommodityPaths tail head source sink paths ∧
    (∀ k p, p ∈ paths k → 0 ≤ Λ k p) ∧
      (∀ k, Finset.sum (paths k) (fun p ↦ Λ k p) = 1) ∧
        (∀ a,
          ∑ k, demand k * commodityPathFlow paths Λ k a ≤
            arcCapacity a * y a) ∧
          ∀ a, 0 ≤ y a ∧ y a ≤ 1

section

variable [Fintype A]

/-- The objective value of the commodity-path Dantzig-Wolfe reformulation. -/
@[expose]
def commodityPathObjective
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

/-- Commodity-path coefficients and shared arc openings are feasible if the columns enumerate
all directed commodity paths, the coefficients on those paths are nonnegative and sum to one
per commodity, the projected flows satisfy the shared arc capacities, and the openings lie
in the unit interval. -/
theorem CommodityPathFeasible.of_constraints
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (h_paths : EnumeratesCommodityPaths tail head source sink paths)
    (h_nonneg : ∀ k p, p ∈ paths k → 0 ≤ Λ k p)
    (h_convexity : ∀ k, Finset.sum (paths k) (fun p ↦ Λ k p) = 1)
    (h_capacity : ∀ a,
      ∑ k, demand k * commodityPathFlow paths Λ k a ≤ arcCapacity a * y a)
    (h_bounds : ∀ a, 0 ≤ y a ∧ y a ≤ 1) :
    CommodityPathFeasible
        tail head source sink demand arcCapacity paths y Λ := by
  -- Package the path enumeration, convexity data, and shared capacity/bound constraints.
  exact ⟨h_paths, h_nonneg, h_convexity, h_capacity, h_bounds⟩

/-- Path enumeration is one component of `CommodityPathFeasible`. -/
theorem CommodityPathFeasible.paths
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (hfeasible : CommodityPathFeasible
      tail head source sink demand arcCapacity paths y Λ) :
      EnumeratesCommodityPaths tail head source sink paths := by
  -- Project the path-enumeration component out of the feasible-set conjunction.
  exact hfeasible.1

/-- Nonnegativity of the path-column coefficients is one component of
`CommodityPathFeasible`. -/
theorem CommodityPathFeasible.nonneg
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (hfeasible : CommodityPathFeasible
      tail head source sink demand arcCapacity paths y Λ) :
      ∀ k p, p ∈ paths k → 0 ≤ Λ k p := by
  -- Project the path-column nonnegativity conditions out of the feasible-set conjunction.
  exact hfeasible.2.1

/-- The commodity convexity equations are one component of
`CommodityPathFeasible`. -/
theorem CommodityPathFeasible.convexity
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (hfeasible : CommodityPathFeasible
      tail head source sink demand arcCapacity paths y Λ) :
      ∀ k, Finset.sum (paths k) (fun p ↦ Λ k p) = 1 := by
  -- Project the commodity convexity equations out of the feasible-set conjunction.
  exact hfeasible.2.2.1

/-- The shared arc-capacity inequalities are one component of
`CommodityPathFeasible`. -/
theorem CommodityPathFeasible.capacity
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (hfeasible : CommodityPathFeasible
      tail head source sink demand arcCapacity paths y Λ) :
      ∀ a,
        ∑ k, demand k * commodityPathFlow paths Λ k a ≤
          arcCapacity a * y a := by
  -- Project the shared arc-capacity inequalities out of the feasible-set conjunction.
  exact hfeasible.2.2.2.1

/-- Bounds on the opening variables are one component of
`CommodityPathFeasible`. -/
theorem CommodityPathFeasible.bounds
    (tail head : A → V)
    (source sink : K → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (paths : K → Finset (List A))
    (y : A → ℝ)
    (Λ : (k : K) → List A → ℝ)
    (hfeasible : CommodityPathFeasible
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
@[expose]
def arcReducedCost
    (tail head : A → V)
    (fixedCost : A → ℝ)
    (flowCost : K → A → ℝ)
    (pi : K → V → ℝ)
    (sigma : A → ℝ)
    (a : A)
    (q : ArcPattern K) : ℝ :=
  arcColumnCost fixedCost flowCost a q -
    sigma a - ∑ k, (pi k (tail a) - pi k (head a)) * ArcPattern.flowValue q k

/-- An arc-pattern column solves the arc-block pricing problem when it minimizes the reduced cost
over all feasible arc patterns on the chosen arc. -/
@[expose]
def IsOptimalArcPricingColumn
    (tail head : A → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (fixedCost : A → ℝ)
    (flowCost : K → A → ℝ)
    (pi : K → V → ℝ)
    (sigma : A → ℝ)
    (a : A)
    (qStar : ArcPattern K) : Prop :=
  qStar ∈ arcPatterns demand arcCapacity a ∧
    ∀ q ∈ arcPatterns demand arcCapacity a,
      arcReducedCost tail head fixedCost flowCost pi sigma a qStar ≤
        arcReducedCost tail head fixedCost flowCost pi sigma a q

/-- An arc pattern solves the binary knapsack-type pricing problem exactly when it is feasible
and minimizes reduced cost over the feasible patterns on that arc. -/
theorem isOptimalArcPricingColumn_iff
    (tail head : A → V)
    (demand : K → ℝ)
    (arcCapacity : A → ℝ)
    (fixedCost : A → ℝ)
    (flowCost : K → A → ℝ)
    (pi : K → V → ℝ)
    (sigma : A → ℝ)
    (a : A)
    (qStar : ArcPattern K) :
    IsOptimalArcPricingColumn
        tail head demand arcCapacity fixedCost flowCost pi sigma a qStar ↔
      qStar ∈ arcPatterns demand arcCapacity a ∧
        ∀ q ∈ arcPatterns demand arcCapacity a,
          arcReducedCost tail head fixedCost flowCost pi sigma a qStar ≤
            arcReducedCost tail head fixedCost flowCost pi sigma a q := by
  -- This pricing statement is exactly the defining predicate of `IsOptimalArcPricingColumn`.
  rfl

end ArcBlockPricing

/-- The reduced cost of a commodity-path column in the commodity-block reformulation for the dual
multipliers `μ_a` of the arc-capacity inequalities and `σ_k` of the commodity convexity
equation. -/
@[expose]
def commodityPathReducedCost
    (flowCost : K → A → ℝ)
    (demand : K → ℝ)
    (mu : A → ℝ)
    (sigma : K → ℝ)
    (k : K)
    (p : List A) : ℝ :=
  (p.map fun a ↦ flowCost k a + demand k * mu a).sum - sigma k

/-- The reduced cost is the path length for reduced arc lengths `c_a^k + d_k μ_a`, shifted by
subtracting the commodity convexity multiplier. -/
theorem commodityPathReducedCost_eq_pathLength
    (tail head : A → V)
    (source sink : K → V)
    (flowCost : K → A → ℝ)
    (demand : K → ℝ)
    (mu : A → ℝ)
    (sigma : K → ℝ)
    (k : K)
    (p : List A) :
    commodityPathReducedCost flowCost demand mu sigma k p =
      (commodityShortestPathProblem tail head source sink
        (fun k a ↦ flowCost k a + demand k * mu a) k).pathLength p - sigma k := by
  rfl

/-- A path column solves the commodity-block pricing problem when it minimizes the reduced cost
over the enumerated `(s_k,t_k)`-paths of commodity `k`. -/
@[expose]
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
      commodityPathReducedCost flowCost demand mu sigma k pStar ≤
        commodityPathReducedCost flowCost demand mu sigma k p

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
          commodityPathReducedCost flowCost demand mu sigma k pStar ≤
            commodityPathReducedCost flowCost demand mu sigma k p := by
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
    (h_paths : EnumeratesCommodityPaths tail head source sink paths) :
    IsOptimalCommodityPathPricingColumn paths flowCost demand mu sigma k pStar ↔
      (commodityShortestPathProblem tail head source sink
        (fun k a ↦ flowCost k a + demand k * mu a) k).IsShortestStPath pStar := by
  let P :=
    commodityShortestPathProblem tail head source sink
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
    rw [commodityPathReducedCost_eq_pathLength
      tail head source sink flowCost demand mu sigma k pStar,
      commodityPathReducedCost_eq_pathLength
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
      rw [commodityPathReducedCost_eq_pathLength
        tail head source sink flowCost demand mu sigma k pStar,
        commodityPathReducedCost_eq_pathLength
          tail head source sink flowCost demand mu sigma k p]
      simpa [P] using (sub_le_sub_iff_right (sigma k)).2 hlength

end FixedChargeMulticommodityNetworkDesign.DantzigWolfe
