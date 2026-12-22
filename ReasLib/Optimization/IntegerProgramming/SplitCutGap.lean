/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitObjective

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Objective gaps between a split cut and a split branch

A split cut is valid for the split hull and strictly separates a chosen
parent LP optimum in the open split strip. Such a cut can still leave an
LP optimum arbitrarily far above the optimum of one branch. Two planar
constructions give this gap for the lower and upper branches, respectively.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 9.5.
-/

public section

open scoped Matrix SplitHullNotation

variable {p : ℕ}

/-- A split cut from the chosen disjunction is a valid inequality for the split hull that cuts off
the point `xBar`. -/
@[expose] def IsSplitCutAt
    (P : Set (Fin p → ℝ))
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xBar : Fin p → ℝ)
    (α : Fin p → ℝ)
    (β : ℝ) : Prop :=
  is_valid_inequality (P^(π, π0)) α β ∧
    β < α ⬝ᵥ xBar

/-- `IsSplitCutAt P π π0 xBar α β` unfolds to the conjunction that
`α x ≤ β` is valid for the split hull `P^(π, π₀)` and cuts off `xBar`. -/
theorem isSplitCutAt_iff
    (P : Set (Fin p → ℝ))
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xBar : Fin p → ℝ)
    (α : Fin p → ℝ)
    (β : ℝ) :
    IsSplitCutAt P π π0 xBar α β ↔
      is_valid_inequality (P^(π, π0)) α β ∧
        β < α ⬝ᵥ xBar :=
  Iff.rfl

/-- A split cut from the chosen disjunction is valid on the split hull `P^(π, π₀)`. -/
theorem IsSplitCutAt.valid
    {P : Set (Fin p → ℝ)}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    {xBar : Fin p → ℝ}
    {α : Fin p → ℝ}
    {β : ℝ}
    (hcut : IsSplitCutAt P π π0 xBar α β) :
    is_valid_inequality (P^(π, π0)) α β :=
  hcut.1

/-- A split cut from the chosen disjunction strictly cuts off the point `xBar`. -/
theorem IsSplitCutAt.cutsOff
    {P : Set (Fin p → ℝ)}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    {xBar : Fin p → ℝ}
    {α : Fin p → ℝ}
    {β : ℝ}
    (hcut : IsSplitCutAt P π π0 xBar α β) :
    β < α ⬝ᵥ xBar :=
  hcut.2

/-- A split cut from the chosen disjunction excludes `xBar` from the split hull `P^(π, π₀)`. -/
theorem IsSplitCutAt.not_mem_splitHull
    {P : Set (Fin p → ℝ)}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    {xBar : Fin p → ℝ}
    {α : Fin p → ℝ}
    {β : ℝ}
    (hcut : IsSplitCutAt P π π0 xBar α β) :
    xBar ∉ P^(π, π0) := by
  intro hxBar
  rcases hcut with ⟨hvalid, hlt⟩
  rw [is_valid_inequality_iff] at hvalid
  exact not_le_of_gt hlt (hvalid hxBar)

namespace SplitCutGap

/-- The real objective value over the relaxation obtained by adding the inequality
`α ⬝ᵥ x ≤ β` to `P`. -/
noncomputable abbrev cutValue
    (P : Set (Fin p → ℝ))
    (c : Fin p → ℝ)
    (α : Fin p → ℝ)
    (β : ℝ) : ℝ :=
  linear_objective_value (P ∩ {x : Fin p → ℝ | α ⬝ᵥ x ≤ β}) c

/-- A gap configuration consists of a polyhedral LP relaxation with an optimal solution crossing
the chosen split disjunction, together with a split cut from that disjunction. -/
@[expose] def Configuration
    (P : Set (Fin p → ℝ))
    (c xBar : Fin p → ℝ)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (α : Fin p → ℝ)
    (β : ℝ) : Prop :=
  is_polyhedron P ∧
    IsNodeOptimalPoint P c xBar ∧
      xBar ∈ split_strip π π0 ∧
        IsSplitCutAt P π π0 xBar α β

/-- `Configuration` records polyhedrality of `P`, optimality of `xBar` for the
LP objective, membership of `xBar` in the split strip, and the chosen split cut. -/
theorem configuration_iff
    (P : Set (Fin p → ℝ))
    (c xBar : Fin p → ℝ)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (α : Fin p → ℝ)
    (β : ℝ) :
    Configuration P c xBar π π0 α β ↔
      is_polyhedron P ∧
        IsNodeOptimalPoint P c xBar ∧
          xBar ∈ split_strip π π0 ∧
            IsSplitCutAt P π π0 xBar α β :=
  Iff.rfl

/-- In a gap configuration, the LP relaxation `P` is a polyhedron. -/
theorem Configuration.isPolyhedron
    {P : Set (Fin p → ℝ)}
    {c xBar : Fin p → ℝ}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    {α : Fin p → ℝ}
    {β : ℝ}
    (hgap : Configuration P c xBar π π0 α β) :
    is_polyhedron P :=
  hgap.1

/-- In a gap configuration, the LP relaxation `P` is convex. -/
theorem Configuration.convex
    {P : Set (Fin p → ℝ)}
    {c xBar : Fin p → ℝ}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    {α : Fin p → ℝ}
    {β : ℝ}
    (hgap : Configuration P c xBar π π0 α β) :
    Convex ℝ P :=
  is_polyhedron.convex hgap.isPolyhedron

/-- In a gap configuration, `xBar` is an optimal solution of the LP relaxation over `P`. -/
theorem Configuration.isNodeOptimalPoint
    {P : Set (Fin p → ℝ)}
    {c xBar : Fin p → ℝ}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    {α : Fin p → ℝ}
    {β : ℝ}
    (hgap : Configuration P c xBar π π0 α β) :
    IsNodeOptimalPoint P c xBar :=
  hgap.2.1

/-- In a gap configuration, `xBar` lies in the chosen split strip. -/
theorem Configuration.mem_splitStrip
    {P : Set (Fin p → ℝ)}
    {c xBar : Fin p → ℝ}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    {α : Fin p → ℝ}
    {β : ℝ}
    (hgap : Configuration P c xBar π π0 α β) :
    xBar ∈ split_strip π π0 :=
  hgap.2.2.1

/-- In a gap configuration, `α x ≤ β` is a split cut from the chosen disjunction. -/
theorem Configuration.isSplitCutAt
    {P : Set (Fin p → ℝ)}
    {c xBar : Fin p → ℝ}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    {α : Fin p → ℝ}
    {β : ℝ}
    (hgap : Configuration P c xBar π π0 α β) :
    IsSplitCutAt P π π0 xBar α β :=
  hgap.2.2.2

/-- In a gap configuration, the LP optimum `xBar` is excluded from the split hull `P^(π, π₀)`. -/
theorem Configuration.not_mem_splitHull
    {P : Set (Fin p → ℝ)}
    {c xBar : Fin p → ℝ}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    {α : Fin p → ℝ}
    {β : ℝ}
    (hgap : Configuration P c xBar π π0 α β) :
    xBar ∉ P^(π, π0) :=
  hgap.isSplitCutAt.not_mem_splitHull

/-- The objective vector `![0, 1]` reads off the second coordinate. -/
private lemma objectiveSecondCoordinate_eq
    (x : Fin 2 → ℝ) :
    (![(0 : ℝ), 1] : Fin 2 → ℝ) ⬝ᵥ x = x 1 := by
  norm_num [dotProduct]

/-- The split vector `![1, 0]` reads off the first coordinate. -/
private lemma splitDotFirstCoordinate_eq
    (x : Fin 2 → ℝ) :
    Int.realDotProduct (![(1 : ℤ), 0] : Fin 2 → ℤ) x = x 0 := by
  norm_num [Int.realDotProduct, dotProduct]

/-- The six-inequality region for the lower-branch gap construction. Its lower
split branch forces the origin, and the cut retains `![1, T]` for `T ≥ 0`. -/
private def leftGapExamplePolyhedron
    (T : ℝ) : Set (Fin 2 → ℝ) :=
  primal_feasible_region
    !![(-1 : ℝ), 0;
      1, 0;
      0, -1;
      0, 1;
      -(2 * (T + 1)), 1;
      2, 1]
    ![(0 : ℝ), 1, 0, T + 1, 0, T + 2]

/-- Membership in the lower-branch gap region is equivalent to its six scalar inequalities. -/
private lemma memLeftGapExamplePolyhedron_iff
    (T : ℝ)
    (x : Fin 2 → ℝ) :
    x ∈ leftGapExamplePolyhedron T ↔
      0 ≤ x 0 ∧
        x 0 ≤ 1 ∧
        0 ≤ x 1 ∧
        x 1 ≤ T + 1 ∧
        x 1 ≤ 2 * (T + 1) * x 0 ∧
        x 1 ≤ T + 2 - 2 * x 0 := by
  rw [leftGapExamplePolyhedron, mem_primal_feasible_region_iff]
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have h4 := hx 4
    have h5 := hx 5
    -- Rewrite the six matrix rows into the source-facing scalar inequalities.
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hrow : -x 0 ≤ 0 := by
        simpa [Matrix.mulVec, dotProduct] using h0
      linarith
    · simpa [Matrix.mulVec, dotProduct] using h1
    · have hrow : -x 1 ≤ 0 := by
        simpa [Matrix.mulVec, dotProduct] using h2
      linarith
    · simpa [Matrix.mulVec, dotProduct] using h3
    · have hrow : -(2 * (T + 1)) * x 0 + x 1 ≤ 0 := by
        simpa [Matrix.mulVec, dotProduct] using h4
      linarith
    · have hrow : 2 * x 0 + x 1 ≤ T + 2 := by
        simpa [Matrix.mulVec, dotProduct] using h5
      linarith
  · rintro ⟨hx0_nonneg, hx0_le_one, hx1_nonneg, hx1_le_top, hx1_le_diag, hx1_le_side⟩
    -- Reassemble the matrix system from the normalized scalar inequalities.
    intro i
    fin_cases i
    · have hrow : -x 0 ≤ 0 := by
        linarith
      simpa [Matrix.mulVec, dotProduct] using hrow
    · simpa [Matrix.mulVec, dotProduct] using hx0_le_one
    · have hrow : -x 1 ≤ 0 := by
        linarith
      simpa [Matrix.mulVec, dotProduct] using hrow
    · simpa [Matrix.mulVec, dotProduct] using hx1_le_top
    · have hrow : -(2 * (T + 1)) * x 0 + x 1 ≤ 0 := by
        linarith
      simpa [Matrix.mulVec, dotProduct] using hrow
    · have hrow : 2 * x 0 + x 1 ≤ T + 2 := by
        linarith
      simpa [Matrix.mulVec, dotProduct] using hrow

/-- Every point in the lower split branch of the lower-branch gap region is `![0, 0]`. -/
private lemma leftGapLowerBranchCollapse
    {T : ℝ}
    {x : Fin 2 → ℝ}
    (hx : x ∈ split_branch_lower (leftGapExamplePolyhedron T) ![(1 : ℤ), 0] 0) :
    x = ![(0 : ℝ), 0] := by
  rcases (mem_split_branch_lower_iff).1 hx with ⟨hxP, hxLower⟩
  rcases (memLeftGapExamplePolyhedron_iff T x).1 hxP with
    ⟨hx0_nonneg, -, hx1_nonneg, -, hx1_le_diag, -⟩
  have hx0_le_zero : x 0 ≤ 0 := by
    simpa [splitDotFirstCoordinate_eq] using hxLower
  have hx0_eq : x 0 = 0 := by
    linarith
  have hx1_le_zero : x 1 ≤ 0 := by
    simpa [hx0_eq] using hx1_le_diag
  have hx1_eq : x 1 = 0 := by
    linarith
  -- Collapse the branch point coordinatewise.
  funext i
  fin_cases i
  · simp [hx0_eq]
  · simp [hx1_eq]

/-- The six-inequality region for the upper-branch gap construction. Its upper
split branch forces `![1, 0]`, and the cut retains `![0, T]` for `T ≥ 0`. -/
private def rightGapExamplePolyhedron
    (T : ℝ) : Set (Fin 2 → ℝ) :=
  primal_feasible_region
    !![(-1 : ℝ), 0;
      1, 0;
      0, -1;
      0, 1;
      -2, 1;
      2 * (T + 1), 1]
    ![(0 : ℝ), 1, 0, T + 1, T, 2 * (T + 1)]

/-- Membership in the upper-branch gap region is equivalent to its six scalar inequalities. -/
private lemma memRightGapExamplePolyhedron_iff
    (T : ℝ)
    (x : Fin 2 → ℝ) :
    x ∈ rightGapExamplePolyhedron T ↔
      0 ≤ x 0 ∧
        x 0 ≤ 1 ∧
        0 ≤ x 1 ∧
        x 1 ≤ T + 1 ∧
        x 1 ≤ T + 2 * x 0 ∧
        x 1 ≤ 2 * (T + 1) * (1 - x 0) := by
  rw [rightGapExamplePolyhedron, mem_primal_feasible_region_iff]
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have h4 := hx 4
    have h5 := hx 5
    -- Rewrite the six matrix rows into the mirrored scalar inequalities.
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hrow : -x 0 ≤ 0 := by
        simpa [Matrix.mulVec, dotProduct] using h0
      linarith
    · simpa [Matrix.mulVec, dotProduct] using h1
    · have hrow : -x 1 ≤ 0 := by
        simpa [Matrix.mulVec, dotProduct] using h2
      linarith
    · simpa [Matrix.mulVec, dotProduct] using h3
    · have hrow : -2 * x 0 + x 1 ≤ T := by
        simpa [Matrix.mulVec, dotProduct] using h4
      linarith
    · have hrow : 2 * (T + 1) * x 0 + x 1 ≤ 2 * (T + 1) := by
        simpa [Matrix.mulVec, dotProduct] using h5
      linarith
  · rintro ⟨hx0_nonneg, hx0_le_one, hx1_nonneg, hx1_le_top, hx1_le_diag, hx1_le_side⟩
    -- Reassemble the matrix system from the normalized scalar inequalities.
    intro i
    fin_cases i
    · have hrow : -x 0 ≤ 0 := by
        linarith
      simpa [Matrix.mulVec, dotProduct] using hrow
    · simpa [Matrix.mulVec, dotProduct] using hx0_le_one
    · have hrow : -x 1 ≤ 0 := by
        linarith
      simpa [Matrix.mulVec, dotProduct] using hrow
    · simpa [Matrix.mulVec, dotProduct] using hx1_le_top
    · have hrow : -2 * x 0 + x 1 ≤ T := by
        linarith
      simpa [Matrix.mulVec, dotProduct] using hrow
    · have hrow : 2 * (T + 1) * x 0 + x 1 ≤ 2 * (T + 1) := by
        linarith
      simpa [Matrix.mulVec, dotProduct] using hrow

/-- Every point in the upper split branch of the upper-branch gap region is `![1, 0]`. -/
private lemma rightGapUpperBranchCollapse
    {T : ℝ}
    {x : Fin 2 → ℝ}
    (hx : x ∈ split_branch_upper (rightGapExamplePolyhedron T) ![(1 : ℤ), 0] 0) :
    x = ![(1 : ℝ), 0] := by
  rcases (mem_split_branch_upper_iff).1 hx with ⟨hxP, hxUpper⟩
  rcases (memRightGapExamplePolyhedron_iff T x).1 hxP with
    ⟨-, hx0_le_one, hx1_nonneg, -, -, hx1_le_side⟩
  have hx0_ge_one : 1 ≤ x 0 := by
    simpa [splitDotFirstCoordinate_eq] using hxUpper
  have hx0_eq : x 0 = 1 := by
    linarith
  have hx1_le_zero : x 1 ≤ 0 := by
    simpa [hx0_eq] using hx1_le_side
  have hx1_eq : x 1 = 0 := by
    linarith
  -- Collapse the branch point coordinatewise.
  funext i
  fin_cases i
  · simp [hx0_eq]
  · simp [hx1_eq]

/-- For every real `M`, there is a polyhedral LP relaxation with an optimal point in an
open split strip and a cut from that split. Both the lower branch and the cut LP attain
their maxima, and the cut LP value is at least the lower branch value plus `M`. -/
theorem exists_lowerValue_add_le_cutValue
    (M : ℝ) :
    ∃ (p : ℕ)
      (P : Set (Fin p → ℝ))
      (c xBar xMinus xHat : Fin p → ℝ)
      (π : Fin p → ℤ)
      (π0 : ℤ)
      (α : Fin p → ℝ)
      (β : ℝ)
      (_hP : is_polyhedron P)
      (_hBarOpt : IsNodeOptimalPoint P c xBar)
      (_hxBarStrip : xBar ∈ split_strip π π0)
      (_hcut : IsSplitCutAt P π π0 xBar α β)
      (_hMinusOpt : IsNodeOptimalPoint (split_branch_lower P π π0) c xMinus)
      (_hHatOpt : IsNodeOptimalPoint (P ∩ {x : Fin p → ℝ | α ⬝ᵥ x ≤ β}) c xHat),
      SplitObjective.lowerValue P c π π0 + M ≤
        cutValue P c α β := by
  let T : ℝ := |M| + 1
  let P : Set (Fin 2 → ℝ) := leftGapExamplePolyhedron T
  let c : Fin 2 → ℝ := ![(0 : ℝ), 1]
  let xBar : Fin 2 → ℝ := ![((1 : ℝ) / 2), T + 1]
  let xMinus : Fin 2 → ℝ := ![(0 : ℝ), 0]
  let xHat : Fin 2 → ℝ := ![(1 : ℝ), T]
  let π : Fin 2 → ℤ := ![(1 : ℤ), 0]
  let π0 : ℤ := 0
  let α : Fin 2 → ℝ := ![-T, 1]
  let β : ℝ := 0
  have hT_nonneg : 0 ≤ T := by
    -- The gap parameter `T = |M| + 1` is nonnegative.
    dsimp [T]
    nlinarith [abs_nonneg M]
  have hM_le_T : M ≤ T := by
    -- `|M| + 1` dominates the prescribed target gap `M`.
    dsimp [T]
    nlinarith [le_abs_self M]
  have hP : is_polyhedron P := by
    -- The example is presented directly as a matrix polyhedron.
    dsimp [P, leftGapExamplePolyhedron]
    exact
      ⟨6,
        !![(-1 : ℝ), 0;
          1, 0;
          0, -1;
          0, 1;
          -(2 * (T + 1)), 1;
          2, 1],
        ![(0 : ℝ), 1, 0, T + 1, 0, T + 2],
        rfl⟩
  have hxBar_mem : xBar ∈ P := by
    -- Read feasibility of `xBar = ![1/2, T + 1]` from the normalized inequalities.
    dsimp [P, xBar]
    rw [memLeftGapExamplePolyhedron_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · have hrow : 0 ≤ T + 1 := by
        linarith
      simpa using hrow
    · simp
    · have hEq : T + 1 = 2 * (T + 1) * ((1 : ℝ) / 2) := by
        ring
      simpa [xBar] using hEq.le
    · have hrow : T + 1 ≤ T + 2 - (1 : ℝ) := by
        linarith
      simpa [xBar] using hrow
  have hBarOpt : IsNodeOptimalPoint P c xBar := by
    constructor
    · exact hxBar_mem
    · intro y hy
      have hyP : y ∈ leftGapExamplePolyhedron T := by
        simpa [P] using hy
      rcases (memLeftGapExamplePolyhedron_iff T y).1 hyP with
        ⟨-, -, -, hy1_le, -, -⟩
      -- The row `y₁ ≤ T + 1` already certifies optimality for the second-coordinate objective.
      calc
        c ⬝ᵥ y = y 1 := by
          simpa [c] using objectiveSecondCoordinate_eq y
        _ ≤ T + 1 := hy1_le
        _ = c ⬝ᵥ xBar := by
          dsimp [c, xBar]
          norm_num [dotProduct]
  have hxBarStrip : xBar ∈ split_strip π π0 := by
    -- The chosen LP optimum lies strictly between the two split hyperplanes.
    dsimp [xBar, π, π0]
    rw [mem_split_strip_iff]
    constructor <;> norm_num [splitDotFirstCoordinate_eq]
  have hxMinus_mem : xMinus ∈ split_branch_lower P π π0 := by
    -- The lower-branch witness is the origin.
    rw [mem_split_branch_lower_iff]
    constructor
    · dsimp [P, xMinus]
      rw [memLeftGapExamplePolyhedron_iff]
      refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
      · have hrow : 0 ≤ T + 1 := by
          linarith
        simpa using hrow
      · have hrow : 0 ≤ T + 2 := by
          linarith
        simpa using hrow
    · dsimp [xMinus, π, π0]
      norm_num [splitDotFirstCoordinate_eq]
  have hMinusOpt : IsNodeOptimalPoint (split_branch_lower P π π0) c xMinus := by
    constructor
    · exact hxMinus_mem
    · intro y hy
      have hyCollapse :
          y = xMinus := by
        have hyCollapse' :
            y = ![(0 : ℝ), 0] := by
          simpa [P, π, π0] using
            (leftGapLowerBranchCollapse
              (T := T)
              (x := y)
              (by simpa [P, π, π0] using hy))
        simpa [xMinus] using hyCollapse'
      -- The lower branch is a singleton, so every feasible objective equals the witness value.
      rw [hyCollapse]
  have hcutValidLower :
      is_valid_inequality (split_branch_lower P π π0) α β := by
    rw [is_valid_inequality_iff]
    intro y hy
    have hyCollapse :
        y = ![(0 : ℝ), 0] := by
      simpa [P, π, π0] using
        (leftGapLowerBranchCollapse
          (T := T)
          (x := y)
          (by simpa [P, π, π0] using hy))
    -- On the collapsed lower branch, the cut is tight at the origin.
    rw [hyCollapse]
    dsimp [α, β]
    norm_num [dotProduct]
  have hcutValidUpper :
      is_valid_inequality (split_branch_upper P π π0) α β := by
    rw [is_valid_inequality_iff]
    intro y hy
    rcases (mem_split_branch_upper_iff).1 hy with ⟨hyP, hyUpper⟩
    have hyP' : y ∈ leftGapExamplePolyhedron T := by
      simpa [P] using hyP
    rcases (memLeftGapExamplePolyhedron_iff T y).1 hyP' with
      ⟨-, hy0_le_one, -, -, -, hy1_le_side⟩
    have hy0_ge_one : 1 ≤ y 0 := by
      simpa [π, π0, splitDotFirstCoordinate_eq] using hyUpper
    have hy1_le_T : y 1 ≤ T := by
      linarith
    have hT_le_Tx0 : T ≤ T * y 0 := by
      nlinarith [hT_nonneg, hy0_ge_one]
    have hyCutScalar : -T * y 0 + y 1 ≤ 0 := by
      linarith
    -- The side branch inequality dominates the split cut once `x₀ ≥ 1`.
    simpa [α, β, dotProduct] using hyCutScalar
  have hcutValid : is_valid_inequality (P^(π, π0)) α β := by
    -- Transport the two branchwise validity checks to the split hull.
    exact SplitObjective.validOnHull_of_validOnBranches hcutValidLower hcutValidUpper
  have hcutOff : β < α ⬝ᵥ xBar := by
    -- The split cut excludes the fractional LP optimum.
    dsimp [β, α, xBar]
    norm_num [dotProduct]
    nlinarith [hT_nonneg]
  have hcut :
      IsSplitCutAt P π π0 xBar α β := by
    exact ⟨hcutValid, hcutOff⟩
  have hxHat_mem : xHat ∈ P ∩ {x : Fin 2 → ℝ | α ⬝ᵥ x ≤ β} := by
    constructor
    · dsimp [P, xHat]
      rw [memLeftGapExamplePolyhedron_iff]
      refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      · exact hT_nonneg
      · have hrow : T ≤ T + 1 := by
          linarith
        exact hrow
      · norm_num
        nlinarith [hT_nonneg]
      · simp
    · dsimp [xHat, α, β]
      norm_num [dotProduct]
  have hHatOpt : IsNodeOptimalPoint (P ∩ {x : Fin 2 → ℝ | α ⬝ᵥ x ≤ β}) c xHat := by
    constructor
    · exact hxHat_mem
    · intro y hy
      rcases hy with ⟨hyP, hyCut⟩
      have hyP' : y ∈ leftGapExamplePolyhedron T := by
        simpa [P] using hyP
      rcases (memLeftGapExamplePolyhedron_iff T y).1 hyP' with
        ⟨-, hy0_le_one, -, -, -, -⟩
      have hyCutScalar : -T * y 0 + y 1 ≤ 0 := by
        simpa [α, β, dotProduct] using hyCut
      have hTy_le_T : T * y 0 ≤ T := by
        nlinarith [hT_nonneg, hy0_le_one]
      have hy1_le_T : y 1 ≤ T := by
        linarith
      -- The cut bounds the objective by `T`, attained at `xHat = ![1, T]`.
      calc
        c ⬝ᵥ y = y 1 := by
          simpa [c] using objectiveSecondCoordinate_eq y
        _ ≤ T := hy1_le_T
        _ = c ⬝ᵥ xHat := by
          dsimp [c, xHat]
          norm_num [dotProduct]
  have hMinusValue :
      SplitObjective.lowerValue P c π π0 = c ⬝ᵥ xMinus := by
    -- Rewrite `z⁻` through the chosen lower-branch optimal witness.
    simpa [SplitObjective.lowerValue] using
      IsNodeOptimalPoint.value_eq hMinusOpt
  have hHatValue :
      cutValue P c α β = c ⬝ᵥ xHat := by
    -- Rewrite the cut-LP value through the chosen cut-feasible optimum.
    simpa [cutValue] using
      IsNodeOptimalPoint.value_eq hHatOpt
  refine
    ⟨2, P, c, xBar, xMinus, xHat, π, π0, α, β, hP, hBarOpt, hxBarStrip, hcut,
      hMinusOpt, hHatOpt, ?_⟩
  -- The constructed witnesses realize a gap of at least `M`.
  calc
    SplitObjective.lowerValue P c π π0 + M = c ⬝ᵥ xMinus + M := by
      rw [hMinusValue]
    _ = M := by
      dsimp [c, xMinus]
      norm_num [dotProduct]
    _ ≤ T := hM_le_T
    _ = c ⬝ᵥ xHat := by
      dsimp [c, xHat]
      norm_num [dotProduct]
    _ = cutValue P c α β := by
      rw [hHatValue.symm]

/-- For every real `M`, there is a polyhedral LP relaxation with an optimal point in an
open split strip and a cut from that split. Both the upper branch and the cut LP attain
their maxima, and the cut LP value is at least the upper branch value plus `M`. -/
theorem exists_upperValue_add_le_cutValue
    (M : ℝ) :
    ∃ (p : ℕ)
      (P : Set (Fin p → ℝ))
      (c xBar xPlus xHat : Fin p → ℝ)
      (π : Fin p → ℤ)
      (π0 : ℤ)
      (α : Fin p → ℝ)
      (β : ℝ)
      (_hP : is_polyhedron P)
      (_hBarOpt : IsNodeOptimalPoint P c xBar)
      (_hxBarStrip : xBar ∈ split_strip π π0)
      (_hcut : IsSplitCutAt P π π0 xBar α β)
      (_hPlusOpt : IsNodeOptimalPoint (split_branch_upper P π π0) c xPlus)
      (_hHatOpt : IsNodeOptimalPoint (P ∩ {x : Fin p → ℝ | α ⬝ᵥ x ≤ β}) c xHat),
      SplitObjective.upperValue P c π π0 + M ≤
        cutValue P c α β := by
  let T : ℝ := |M| + 1
  let P : Set (Fin 2 → ℝ) := rightGapExamplePolyhedron T
  let c : Fin 2 → ℝ := ![(0 : ℝ), 1]
  let xBar : Fin 2 → ℝ := ![((1 : ℝ) / 2), T + 1]
  let xPlus : Fin 2 → ℝ := ![(1 : ℝ), 0]
  let xHat : Fin 2 → ℝ := ![(0 : ℝ), T]
  let π : Fin 2 → ℤ := ![(1 : ℤ), 0]
  let π0 : ℤ := 0
  let α : Fin 2 → ℝ := ![T, 1]
  let β : ℝ := T
  have hT_nonneg : 0 ≤ T := by
    -- The mirrored gap parameter is again `|M| + 1`.
    dsimp [T]
    nlinarith [abs_nonneg M]
  have hM_le_T : M ≤ T := by
    -- The chosen `T` still dominates the prescribed target gap.
    dsimp [T]
    nlinarith [le_abs_self M]
  have hP : is_polyhedron P := by
    -- The mirrored example is also presented as a matrix polyhedron.
    dsimp [P, rightGapExamplePolyhedron]
    exact
      ⟨6,
        !![(-1 : ℝ), 0;
          1, 0;
          0, -1;
          0, 1;
          -2, 1;
          2 * (T + 1), 1],
        ![(0 : ℝ), 1, 0, T + 1, T, 2 * (T + 1)],
        rfl⟩
  have hxBar_mem : xBar ∈ P := by
    -- Read feasibility of `xBar = ![1/2, T + 1]` from the mirrored inequalities.
    dsimp [P, xBar]
    rw [memRightGapExamplePolyhedron_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · have hrow : 0 ≤ T + 1 := by
        linarith
      simpa using hrow
    · simp
    · norm_num
    · norm_num
      nlinarith
  have hBarOpt : IsNodeOptimalPoint P c xBar := by
    constructor
    · exact hxBar_mem
    · intro y hy
      have hyP : y ∈ rightGapExamplePolyhedron T := by
        simpa [P] using hy
      rcases (memRightGapExamplePolyhedron_iff T y).1 hyP with
        ⟨-, -, -, hy1_le, -, -⟩
      -- The row `y₁ ≤ T + 1` gives the same parent optimum as in the left example.
      calc
        c ⬝ᵥ y = y 1 := by
          simpa [c] using objectiveSecondCoordinate_eq y
        _ ≤ T + 1 := hy1_le
        _ = c ⬝ᵥ xBar := by
          dsimp [c, xBar]
          norm_num [dotProduct]
  have hxBarStrip : xBar ∈ split_strip π π0 := by
    -- The mirrored parent optimum uses the same disjunction and split-strip point.
    dsimp [xBar, π, π0]
    rw [mem_split_strip_iff]
    constructor <;> norm_num [splitDotFirstCoordinate_eq]
  have hxPlus_mem : xPlus ∈ split_branch_upper P π π0 := by
    -- The upper-branch witness is the corner point `![1, 0]`.
    rw [mem_split_branch_upper_iff]
    constructor
    · dsimp [P, xPlus]
      rw [memRightGapExamplePolyhedron_iff]
      refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
      · have hrow : 0 ≤ T + 1 := by
          linarith
        simpa using hrow
      · have hrow : 0 ≤ T + 2 := by
          linarith
        simpa using hrow
      · simp
    · dsimp [xPlus, π, π0]
      norm_num [splitDotFirstCoordinate_eq]
  have hPlusOpt : IsNodeOptimalPoint (split_branch_upper P π π0) c xPlus := by
    constructor
    · exact hxPlus_mem
    · intro y hy
      have hyCollapse :
          y = xPlus := by
        have hyCollapse' :
            y = ![(1 : ℝ), 0] := by
          simpa [P, π, π0] using
            (rightGapUpperBranchCollapse
              (T := T)
              (x := y)
              (by simpa [P, π, π0] using hy))
        simpa [xPlus] using hyCollapse'
      -- The upper branch is a singleton, so every feasible objective equals the witness value.
      rw [hyCollapse]
  have hcutValidLower :
      is_valid_inequality (split_branch_lower P π π0) α β := by
    rw [is_valid_inequality_iff]
    intro y hy
    rcases (mem_split_branch_lower_iff).1 hy with ⟨hyP, hyLower⟩
    have hyP' : y ∈ rightGapExamplePolyhedron T := by
      simpa [P] using hyP
    rcases (memRightGapExamplePolyhedron_iff T y).1 hyP' with
      ⟨hy0_nonneg, -, -, -, hy1_le_diag, -⟩
    have hy0_le_zero : y 0 ≤ 0 := by
      simpa [π, π0, splitDotFirstCoordinate_eq] using hyLower
    have hy0_eq : y 0 = 0 := by
      linarith
    have hy1_le_T : y 1 ≤ T := by
      nlinarith [hy1_le_diag, hy0_eq]
    have hyCutScalar : T * y 0 + y 1 ≤ T := by
      nlinarith [hy1_le_T, hy0_eq]
    -- On the lower branch, `x₀ = 0`, so the mirrored cut reduces to `y₁ ≤ T`.
    simpa [α, β, dotProduct] using hyCutScalar
  have hcutValidUpper :
      is_valid_inequality (split_branch_upper P π π0) α β := by
    rw [is_valid_inequality_iff]
    intro y hy
    have hyCollapse :
        y = ![(1 : ℝ), 0] := by
      simpa [P, π, π0] using
        (rightGapUpperBranchCollapse
          (T := T)
          (x := y)
          (by simpa [P, π, π0] using hy))
    -- On the collapsed upper branch, the mirrored cut is tight at `![1, 0]`.
    rw [hyCollapse]
    dsimp [α, β]
    norm_num [dotProduct]
  have hcutValid : is_valid_inequality (P^(π, π0)) α β := by
    -- Transport the two branchwise validity checks to the split hull.
    exact SplitObjective.validOnHull_of_validOnBranches hcutValidLower hcutValidUpper
  have hcutOff : β < α ⬝ᵥ xBar := by
    -- The mirrored split cut also excludes the fractional LP optimum.
    dsimp [β, α, xBar]
    norm_num [dotProduct]
    nlinarith [hT_nonneg]
  have hcut :
      IsSplitCutAt P π π0 xBar α β := by
    exact ⟨hcutValid, hcutOff⟩
  have hxHat_mem : xHat ∈ P ∩ {x : Fin 2 → ℝ | α ⬝ᵥ x ≤ β} := by
    constructor
    · dsimp [P, xHat]
      rw [memRightGapExamplePolyhedron_iff]
      refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      · exact hT_nonneg
      · simp
      · simp
      · have hrow : T ≤ 2 * (T + 1) := by
          nlinarith [hT_nonneg]
        simpa using hrow
    · dsimp [xHat, α, β]
      norm_num [dotProduct]
  have hHatOpt : IsNodeOptimalPoint (P ∩ {x : Fin 2 → ℝ | α ⬝ᵥ x ≤ β}) c xHat := by
    constructor
    · exact hxHat_mem
    · intro y hy
      rcases hy with ⟨hyP, hyCut⟩
      have hyP' : y ∈ rightGapExamplePolyhedron T := by
        simpa [P] using hyP
      rcases (memRightGapExamplePolyhedron_iff T y).1 hyP' with
        ⟨hy0_nonneg, -, -, - , -, -⟩
      have hyCutScalar : T * y 0 + y 1 ≤ T := by
        simpa [α, β, dotProduct] using hyCut
      have hy1_le_T : y 1 ≤ T := by
        nlinarith [hyCutScalar, hy0_nonneg, hT_nonneg]
      -- The mirrored cut bounds the objective by `T`, attained at `xHat = ![0, T]`.
      calc
        c ⬝ᵥ y = y 1 := by
          simpa [c] using objectiveSecondCoordinate_eq y
        _ ≤ T := hy1_le_T
        _ = c ⬝ᵥ xHat := by
          dsimp [c, xHat]
          norm_num [dotProduct]
  have hPlusValue :
      SplitObjective.upperValue P c π π0 = c ⬝ᵥ xPlus := by
    -- Rewrite `z⁺` through the chosen upper-branch optimal witness.
    simpa [SplitObjective.upperValue] using
      IsNodeOptimalPoint.value_eq hPlusOpt
  have hHatValue :
      cutValue P c α β = c ⬝ᵥ xHat := by
    -- Rewrite the cut-LP value through the chosen cut-feasible optimum.
    simpa [cutValue] using
      IsNodeOptimalPoint.value_eq hHatOpt
  refine
    ⟨2, P, c, xBar, xPlus, xHat, π, π0, α, β, hP, hBarOpt, hxBarStrip, hcut,
      hPlusOpt, hHatOpt, ?_⟩
  -- The constructed witnesses realize a mirrored gap of at least `M`.
  calc
    SplitObjective.upperValue P c π π0 + M = c ⬝ᵥ xPlus + M := by
      rw [hPlusValue]
    _ = M := by
      dsimp [c, xPlus]
      norm_num [dotProduct]
    _ ≤ T := hM_le_T
    _ = c ⬝ᵥ xHat := by
      dsimp [c, xHat]
      norm_num [dotProduct]
    _ = cutValue P c α β := by
      rw [hHatValue.symm]

end SplitCutGap
