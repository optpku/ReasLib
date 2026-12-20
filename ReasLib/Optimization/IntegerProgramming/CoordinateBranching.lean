/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Branching
public import ReasLib.Optimization.Optimality.LinearObjective
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Directed
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Branching at a fractional coordinate

Consider maximization of a linear objective on a convex set. At a fractional coordinate
of a maximizer, the floor and ceiling split branches have the same respective objective
suprema as the branches that fix the coordinate to the floor and ceiling. The module also
relates those equality-branch values to the fixed-coordinate values at all integer
levels on their respective sides of the split.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 9.
-/

public section

open scoped Matrix
open SingleIntegerBranchNode

namespace CoordinateBranching

variable {n : ℕ}

/-- The coordinate-specialized node LP obtained by restricting `P` with the one-variable
branch-and-bound node `N` on coordinate `j`. -/
@[expose] def feasibleSet
    (P : Set (Fin n → ℝ))
    (j : Fin n)
    (N : SingleIntegerBranchNode) : Set (Fin n → ℝ) :=
  {x | x ∈ P ∧ N.Allows (x j)}

/-- The objective values attained on the coordinate-specialized node LP. -/
@[expose] def objectiveValues
    (P : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    (j : Fin n)
    (N : SingleIntegerBranchNode) : Set ℝ :=
  linear_objective_values (feasibleSet P j N) c

/-- Membership in `feasibleSet P j N` means satisfying the base feasible set
and the one-coordinate branch restriction recorded by `N`. -/
theorem mem_feasibleSet_iff
    {P : Set (Fin n → ℝ)}
    {j : Fin n}
    {N : SingleIntegerBranchNode}
    {x : Fin n → ℝ} :
    x ∈ feasibleSet P j N ↔ x ∈ P ∧ N.Allows (x j) :=
  Iff.rfl

/-- The conditional supremum of the lifted objective values on the coordinate-restricted
feasible set. In particular, an infeasible node has value `⊥`. -/
@[expose] noncomputable def value
    (P : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    (j : Fin n)
    (N : SingleIntegerBranchNode) : WithBot ℝ :=
  LinearObjective.valueWithBot (feasibleSet P j N) c

/-- The lifted conditional objective supremum of the equality branch `x_j = t`. -/
noncomputable abbrev fixedValue
    (P : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    (j : Fin n)
    (t : ℤ) : WithBot ℝ :=
  value P c j (fixed t)

/-- The lifted conditional objective supremum of the left split branch `x_j ≤ t`. -/
noncomputable abbrev leftSplitValue
    (P : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    (j : Fin n)
    (t : ℤ) : WithBot ℝ :=
  value P c j (leftSplit t)

/-- The lifted conditional objective supremum of the right split branch `t ≤ x_j`. -/
noncomputable abbrev rightSplitValue
    (P : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    (j : Fin n)
    (t : ℤ) : WithBot ℝ :=
  value P c j (rightSplit t)

/-- In a convex feasible set with a fractional coordinate at an attained maximizer, each
point of the floor split can be moved to the floor equality branch without decreasing its
objective value. -/
lemma exists_fixedFloor_objective_ge
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    {j : Fin n}
    (hP : Convex ℝ P)
    (hx : IsNodeOptimalPoint P c x)
    (hfrac : Int.fract (x j) ≠ 0)
    {y : Fin n → ℝ}
    (hy :
      y ∈ feasibleSet P j (leftSplit (Int.floor (x j)))) :
    ∃ u,
      u ∈ feasibleSet P j (fixed (Int.floor (x j))) ∧
      c ⬝ᵥ y ≤ c ⬝ᵥ u := by
  -- Move the left-split point along the segment from `y` to the parent optimum `x`
  -- until the `j`-coordinate reaches the floor boundary.
  have hy_branch : y ∈ P ∧ y j ≤ Int.floor (x j) := by
    simpa [mem_feasibleSet_iff] using hy
  have hyP : y ∈ P := hy_branch.1
  have hy_le_floor : y j ≤ Int.floor (x j) := hy_branch.2
  have hfloor_lt_x : (Int.floor (x j) : ℝ) < x j := by
    exact Int.floor_lt_self_iff.2 (Int.fract_ne_zero_iff.1 hfrac)
  let θ : ℝ := ((Int.floor (x j) : ℝ) - y j) / (x j - y j)
  let u : Fin n → ℝ := (1 - θ) • y + θ • x
  have hnum_nonneg : 0 ≤ (Int.floor (x j) : ℝ) - y j := by
    linarith
  have hden_pos : 0 < x j - y j := by
    linarith
  have hden_nonneg : 0 ≤ x j - y j := hden_pos.le
  have hnum_le_den : (Int.floor (x j) : ℝ) - y j ≤ x j - y j := by
    linarith
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    exact div_nonneg hnum_nonneg hden_nonneg
  have hθ_le_one : θ ≤ 1 := by
    dsimp [θ]
    exact (div_le_one hden_pos).2 hnum_le_den
  have h_one_sub_nonneg : 0 ≤ 1 - θ := by
    linarith
  have hweights : (1 - θ) + θ = 1 := by
    ring
  have huP : u ∈ P := by
    -- Convexity keeps the interpolated point inside the parent feasible set.
    exact hP hyP hx.mem h_one_sub_nonneg hθ_nonneg hweights
  have hden_ne : x j - y j ≠ 0 := by
    linarith
  have hu_coord : u j = Int.floor (x j) := by
    -- The interpolation parameter was chosen so the distinguished coordinate lands on the floor.
    calc
      u j = (1 - θ) * y j + θ * x j := by
        simp [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      _ = Int.floor (x j) := by
        dsimp [θ]
        field_simp [hden_ne]
        ring
  have hu_fixed :
      u ∈ feasibleSet P j (fixed (Int.floor (x j))) := by
    refine (mem_feasibleSet_iff).2 ?_
    constructor
    · exact huP
    · simpa [SingleIntegerBranchNode.allows_fixed_iff] using hu_coord
  have hy_obj_le : c ⬝ᵥ y ≤ c ⬝ᵥ x := hx.objective_le hyP
  have hu_objective :
      c ⬝ᵥ u = (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ x) := by
    -- Expand the objective on the convex combination once so the comparison becomes scalar.
    calc
      c ⬝ᵥ u = c ⬝ᵥ ((1 - θ) • y + θ • x) := by
        rfl
      _ = c ⬝ᵥ ((1 - θ) • y) + c ⬝ᵥ (θ • x) := by
        rw [dotProduct_add]
      _ = (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ x) := by
        rw [dotProduct_smul, dotProduct_smul]
        simp [smul_eq_mul]
  have hy_le_hu : c ⬝ᵥ y ≤ c ⬝ᵥ u := by
    -- Replacing part of the weight on `y` by weight on the optimal point `x` can only improve
    -- the objective value.
    have hθ_obj :
        θ * (c ⬝ᵥ y) ≤ θ * (c ⬝ᵥ x) := by
      exact mul_le_mul_of_nonneg_left hy_obj_le hθ_nonneg
    have hsum_le :
        (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ y) ≤
          (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ x) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_right hθ_obj ((1 - θ) * (c ⬝ᵥ y))
    calc
      c ⬝ᵥ y = (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ y) := by
        ring
      _ ≤ (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ x) := hsum_le
      _ = c ⬝ᵥ u := by
        rw [hu_objective]
  exact ⟨u, hu_fixed, hy_le_hu⟩

/-- In a convex feasible set with a fractional coordinate at an attained maximizer, each
point of the ceiling split can be moved to the ceiling equality branch without decreasing its
objective value. -/
lemma exists_fixedCeil_objective_ge
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    {j : Fin n}
    (hP : Convex ℝ P)
    (hx : IsNodeOptimalPoint P c x)
    (hfrac : Int.fract (x j) ≠ 0)
    {y : Fin n → ℝ}
    (hy :
      y ∈ feasibleSet P j (rightSplit (Int.ceil (x j)))) :
    ∃ u,
      u ∈ feasibleSet P j (fixed (Int.ceil (x j))) ∧
      c ⬝ᵥ y ≤ c ⬝ᵥ u := by
  -- Move the right-split point along the segment from `y` to `x`
  -- until the `j`-coordinate reaches the ceiling boundary.
  have hy_branch : y ∈ P ∧ Int.ceil (x j) ≤ y j := by
    simpa [mem_feasibleSet_iff] using hy
  have hyP : y ∈ P := hy_branch.1
  have hceil_le_y : Int.ceil (x j) ≤ y j := hy_branch.2
  have hnotint : x j ∉ Set.range Int.cast := Int.fract_ne_zero_iff.1 hfrac
  have hceil_eq_floor_add_one :
      Int.ceil (x j) = Int.floor (x j) + 1 := by
    exact (Int.ceil_eq_floor_add_one_iff_notMem _).2 hnotint
  have hx_lt_ceil : x j < Int.ceil (x j) := by
    calc
      x j < (Int.floor (x j) : ℝ) + 1 := Int.lt_floor_add_one (x j)
      _ = Int.ceil (x j) := by
        norm_num [hceil_eq_floor_add_one]
  let θ : ℝ := (y j - Int.ceil (x j)) / (y j - x j)
  let u : Fin n → ℝ := (1 - θ) • y + θ • x
  have hnum_nonneg : 0 ≤ y j - Int.ceil (x j) := by
    linarith
  have hden_pos : 0 < y j - x j := by
    linarith
  have hden_nonneg : 0 ≤ y j - x j := hden_pos.le
  have hnum_le_den : y j - Int.ceil (x j) ≤ y j - x j := by
    linarith
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    exact div_nonneg hnum_nonneg hden_nonneg
  have hθ_le_one : θ ≤ 1 := by
    dsimp [θ]
    exact (div_le_one hden_pos).2 hnum_le_den
  have h_one_sub_nonneg : 0 ≤ 1 - θ := by
    linarith
  have hweights : (1 - θ) + θ = 1 := by
    ring
  have huP : u ∈ P := by
    -- Convexity keeps the interpolated point inside the parent feasible set.
    exact hP hyP hx.mem h_one_sub_nonneg hθ_nonneg hweights
  have hden_ne : y j - x j ≠ 0 := by
    linarith
  have hu_coord : u j = Int.ceil (x j) := by
    -- The interpolation parameter was chosen so the distinguished coordinate lands on the ceiling.
    calc
      u j = (1 - θ) * y j + θ * x j := by
        simp [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      _ = Int.ceil (x j) := by
        dsimp [θ]
        field_simp [hden_ne]
        ring
  have hu_fixed :
      u ∈ feasibleSet P j (fixed (Int.ceil (x j))) := by
    refine (mem_feasibleSet_iff).2 ?_
    constructor
    · exact huP
    · simpa [SingleIntegerBranchNode.allows_fixed_iff] using hu_coord
  have hy_obj_le : c ⬝ᵥ y ≤ c ⬝ᵥ x := hx.objective_le hyP
  have hu_objective :
      c ⬝ᵥ u = (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ x) := by
    -- Expand the objective on the convex combination once so the comparison becomes scalar.
    calc
      c ⬝ᵥ u = c ⬝ᵥ ((1 - θ) • y + θ • x) := by
        rfl
      _ = c ⬝ᵥ ((1 - θ) • y) + c ⬝ᵥ (θ • x) := by
        rw [dotProduct_add]
      _ = (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ x) := by
        rw [dotProduct_smul, dotProduct_smul]
        simp [smul_eq_mul]
  have hy_le_hu : c ⬝ᵥ y ≤ c ⬝ᵥ u := by
    -- Replacing part of the weight on `y` by weight on the optimal point `x` again improves
    -- the objective value.
    have hθ_obj :
        θ * (c ⬝ᵥ y) ≤ θ * (c ⬝ᵥ x) := by
      exact mul_le_mul_of_nonneg_left hy_obj_le hθ_nonneg
    have hsum_le :
        (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ y) ≤
          (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ x) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_right hθ_obj ((1 - θ) * (c ⬝ᵥ y))
    calc
      c ⬝ᵥ y = (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ y) := by
        ring
      _ ≤ (1 - θ) * (c ⬝ᵥ y) + θ * (c ⬝ᵥ x) := hsum_le
      _ = c ⬝ᵥ u := by
        rw [hu_objective]
  exact ⟨u, hu_fixed, hy_le_hu⟩

/-- At a fractional coordinate of a maximizer on a convex feasible set, the floor equality
branch and the left split branch have the same lifted objective value. -/
lemma leftSplitValue_eq_fixedFloorValue
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    {j : Fin n}
    (hP : Convex ℝ P)
    (hx : IsNodeOptimalPoint P c x)
    (hfrac : Int.fract (x j) ≠ 0) :
    leftSplitValue P c j (Int.floor (x j)) =
      fixedValue P c j (Int.floor (x j)) := by
  have hleft_subset_parent :
      feasibleSet P j (leftSplit (Int.floor (x j))) ⊆ P := by
    intro y hy
    exact (mem_feasibleSet_iff.1 hy).1
  have hfixed_subset_parent :
      feasibleSet P j (fixed (Int.floor (x j))) ⊆ P := by
    intro y hy
    exact (mem_feasibleSet_iff.1 hy).1
  have hBleft :
      BddAbove ((((↑) : ℝ → WithBot ℝ) ''
        linear_objective_values
          (feasibleSet P j (leftSplit (Int.floor (x j)))) c)) := by
    exact LinearObjective.bddAbove_liftedValues_of_subset_of_optimalPoint hleft_subset_parent hx
  have hBfixed :
      BddAbove ((((↑) : ℝ → WithBot ℝ) ''
        linear_objective_values
          (feasibleSet P j (fixed (Int.floor (x j)))) c)) := by
    exact LinearObjective.bddAbove_liftedValues_of_subset_of_optimalPoint hfixed_subset_parent hx
  have hfixed_subset_left :
      feasibleSet P j (fixed (Int.floor (x j))) ⊆
        feasibleSet P j (leftSplit (Int.floor (x j))) := by
    intro y hy
    have hy_fixed : y ∈ P ∧ y j = Int.floor (x j) := by
      simpa [mem_feasibleSet_iff] using hy
    refine (mem_feasibleSet_iff).2 ?_
    constructor
    · exact hy_fixed.1
    · simp [SingleIntegerBranchNode.allows_leftSplit_iff, hy_fixed.2]
  apply le_antisymm
  · -- Compare the attained objective values pointwise.
    simp only [leftSplitValue, fixedValue,
      value, LinearObjective.valueWithBot_eq_sSup]
    set Sleft : Set (WithBot ℝ) := (((↑) : ℝ → WithBot ℝ) ''
      linear_objective_values
        (feasibleSet P j (leftSplit (Int.floor (x j)))) c)
    set Sfixed : Set (WithBot ℝ) := (((↑) : ℝ → WithBot ℝ) ''
      linear_objective_values
        (feasibleSet P j (fixed (Int.floor (x j)))) c)
    have hdir_left : DirectedOn (· ≤ ·) Sleft := by
      change DirectedOn (· ≤ ·)
        ((((↑) : ℝ → WithBot ℝ) ''
          linear_objective_values
            (feasibleSet P j (leftSplit (Int.floor (x j)))) c))
      exact DirectedOn.of_linearOrder Sleft
    have hdir_fixed : DirectedOn (· ≤ ·) Sfixed := by
      change DirectedOn (· ≤ ·)
        ((((↑) : ℝ → WithBot ℝ) ''
          linear_objective_values
            (feasibleSet P j (fixed (Int.floor (x j)))) c))
      exact DirectedOn.of_linearOrder Sfixed
    have hBleft' : BddAbove Sleft := by
      simpa [Sleft] using hBleft
    have hBfixed' : BddAbove Sfixed := by
      simpa [Sfixed] using hBfixed
    by_cases hSleft : Sleft.Nonempty
    · refine (hdir_left.csSup_le_iff hBleft' hSleft).2 ?_
      intro z hz
      rcases hz with ⟨r, hr, rfl⟩
      rcases hr with ⟨y, hy, rfl⟩
      obtain ⟨u, hu, hyu⟩ := exists_fixedFloor_objective_ge hP hx hfrac hy
      have hu_mem : (((c ⬝ᵥ u : ℝ) : WithBot ℝ)) ∈ Sfixed := by
        refine ⟨c ⬝ᵥ u, ?_, rfl⟩
        exact ⟨u, hu, rfl⟩
      have hyu_lift :
          (((c ⬝ᵥ y : ℝ) : WithBot ℝ)) ≤ ((c ⬝ᵥ u : ℝ) : WithBot ℝ) := by
        exact_mod_cast hyu
      exact le_trans hyu_lift (hdir_fixed.le_csSup hBfixed' hu_mem)
    · have hSleft_empty : Sleft = ∅ := Set.not_nonempty_iff_eq_empty.1 hSleft
      rw [hSleft_empty]
      simp
  · -- The easy direction comes from the equality branch being a subset of the left split branch.
    simpa [leftSplitValue, fixedValue, value]
      using LinearObjective.valueWithBot_mono hfixed_subset_left hBleft

/-- At a fractional coordinate of a maximizer on a convex feasible set, the ceiling equality
branch and the right split branch have the same lifted objective value. -/
lemma rightSplitValue_eq_fixedCeilValue
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    {j : Fin n}
    (hP : Convex ℝ P)
    (hx : IsNodeOptimalPoint P c x)
    (hfrac : Int.fract (x j) ≠ 0) :
    rightSplitValue P c j (Int.ceil (x j)) =
      fixedValue P c j (Int.ceil (x j)) := by
  have hright_subset_parent :
      feasibleSet P j (rightSplit (Int.ceil (x j))) ⊆ P := by
    intro y hy
    exact (mem_feasibleSet_iff.1 hy).1
  have hfixed_subset_parent :
      feasibleSet P j (fixed (Int.ceil (x j))) ⊆ P := by
    intro y hy
    exact (mem_feasibleSet_iff.1 hy).1
  have hBright :
      BddAbove ((((↑) : ℝ → WithBot ℝ) ''
        linear_objective_values
          (feasibleSet P j (rightSplit (Int.ceil (x j)))) c)) := by
    exact LinearObjective.bddAbove_liftedValues_of_subset_of_optimalPoint hright_subset_parent hx
  have hBfixed :
      BddAbove ((((↑) : ℝ → WithBot ℝ) ''
        linear_objective_values
          (feasibleSet P j (fixed (Int.ceil (x j)))) c)) := by
    exact LinearObjective.bddAbove_liftedValues_of_subset_of_optimalPoint hfixed_subset_parent hx
  have hfixed_subset_right :
      feasibleSet P j (fixed (Int.ceil (x j))) ⊆
        feasibleSet P j (rightSplit (Int.ceil (x j))) := by
    intro y hy
    have hy_fixed : y ∈ P ∧ y j = Int.ceil (x j) := by
      simpa [mem_feasibleSet_iff] using hy
    refine (mem_feasibleSet_iff).2 ?_
    constructor
    · exact hy_fixed.1
    · simp [SingleIntegerBranchNode.allows_rightSplit_iff, hy_fixed.2]
  apply le_antisymm
  · -- Compare the attained objective values using the ceiling boundary witnesses.
    simp only [rightSplitValue, fixedValue,
      value, LinearObjective.valueWithBot_eq_sSup]
    set Sright : Set (WithBot ℝ) := (((↑) : ℝ → WithBot ℝ) ''
      linear_objective_values
        (feasibleSet P j (rightSplit (Int.ceil (x j)))) c)
    set Sfixed : Set (WithBot ℝ) := (((↑) : ℝ → WithBot ℝ) ''
      linear_objective_values
        (feasibleSet P j (fixed (Int.ceil (x j)))) c)
    have hdir_right : DirectedOn (· ≤ ·) Sright := by
      change DirectedOn (· ≤ ·)
        ((((↑) : ℝ → WithBot ℝ) ''
          linear_objective_values
            (feasibleSet P j (rightSplit (Int.ceil (x j)))) c))
      exact DirectedOn.of_linearOrder Sright
    have hdir_fixed : DirectedOn (· ≤ ·) Sfixed := by
      change DirectedOn (· ≤ ·)
        ((((↑) : ℝ → WithBot ℝ) ''
          linear_objective_values
            (feasibleSet P j (fixed (Int.ceil (x j)))) c))
      exact DirectedOn.of_linearOrder Sfixed
    have hBright' : BddAbove Sright := by
      simpa [Sright] using hBright
    have hBfixed' : BddAbove Sfixed := by
      simpa [Sfixed] using hBfixed
    by_cases hSright : Sright.Nonempty
    · refine (hdir_right.csSup_le_iff hBright' hSright).2 ?_
      intro z hz
      rcases hz with ⟨r, hr, rfl⟩
      rcases hr with ⟨y, hy, rfl⟩
      obtain ⟨u, hu, hyu⟩ := exists_fixedCeil_objective_ge hP hx hfrac hy
      have hu_mem : (((c ⬝ᵥ u : ℝ) : WithBot ℝ)) ∈ Sfixed := by
        refine ⟨c ⬝ᵥ u, ?_, rfl⟩
        exact ⟨u, hu, rfl⟩
      have hyu_lift :
          (((c ⬝ᵥ y : ℝ) : WithBot ℝ)) ≤ ((c ⬝ᵥ u : ℝ) : WithBot ℝ) := by
        exact_mod_cast hyu
      exact le_trans hyu_lift (hdir_fixed.le_csSup hBfixed' hu_mem)
    · have hSright_empty : Sright = ∅ := Set.not_nonempty_iff_eq_empty.1 hSright
      rw [hSright_empty]
      simp
  · -- The equality branch is contained in the right split branch.
    simpa [rightSplitValue, fixedValue, value]
      using LinearObjective.valueWithBot_mono hfixed_subset_right hBright

/-- For a fractional nonnegative coordinate of a maximizer on a convex feasible set, the
floor equality branch gives the greatest value among integer equality branches from zero to
the floor, inclusive. -/
lemma isGreatest_fixedFloorValue
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    {j : Fin n}
    (hP : Convex ℝ P)
    (hx : IsNodeOptimalPoint P c x)
    (hx_nonneg : 0 ≤ x j)
    (hfrac : Int.fract (x j) ≠ 0) :
    IsGreatest
      ((fun t : ℤ ↦ fixedValue P c j t) '' Set.Icc (0 : ℤ) (Int.floor (x j)))
      (fixedValue P c j (Int.floor (x j))) := by
  have hleft_subset_parent :
      feasibleSet P j (leftSplit (Int.floor (x j))) ⊆ P := by
    intro y hy
    exact (mem_feasibleSet_iff.1 hy).1
  have hBleft :
      BddAbove ((((↑) : ℝ → WithBot ℝ) ''
        linear_objective_values
          (feasibleSet P j (leftSplit (Int.floor (x j)))) c)) := by
    exact LinearObjective.bddAbove_liftedValues_of_subset_of_optimalPoint hleft_subset_parent hx
  refine ⟨?_, ?_⟩
  · -- The floor index itself belongs to the left discrete index range.
    refine ⟨Int.floor (x j), ?_, rfl⟩
    constructor
    · exact Int.floor_nonneg.mpr hx_nonneg
    · exact le_rfl
  · -- Every smaller equality branch is contained in the floor left split, so its value is smaller.
    intro z hz
    rcases hz with ⟨t, ht, rfl⟩
    have hfixed_subset_left :
        feasibleSet P j (fixed t) ⊆
          feasibleSet P j (leftSplit (Int.floor (x j))) := by
      intro y hy
      have hy_fixed : y ∈ P ∧ y j = t := by
        simpa [mem_feasibleSet_iff] using hy
      have ht_real : (t : ℝ) ≤ Int.floor (x j) := by
        exact_mod_cast ht.2
      refine (mem_feasibleSet_iff).2 ?_
      constructor
      · exact hy_fixed.1
      · simpa [SingleIntegerBranchNode.allows_leftSplit_iff, hy_fixed.2] using ht_real
    calc
      fixedValue P c j t ≤
          leftSplitValue P c j (Int.floor (x j)) := by
            simpa [leftSplitValue, fixedValue,
              value] using
              LinearObjective.valueWithBot_mono hfixed_subset_left hBleft
      _ = fixedValue P c j (Int.floor (x j)) := by
            exact leftSplitValue_eq_fixedFloorValue hP hx hfrac

/-- For a fractional coordinate of a maximizer on a convex feasible set bounded by `u` at
that point, the ceiling equality branch gives the greatest value among integer equality
branches from the ceiling to `u`, inclusive. -/
lemma isGreatest_fixedCeilValue
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    {j : Fin n}
    {u : ℕ}
    (hP : Convex ℝ P)
    (hx : IsNodeOptimalPoint P c x)
    (hx_le_u : x j ≤ u)
    (hfrac : Int.fract (x j) ≠ 0) :
    IsGreatest
      ((fun t : ℤ ↦ fixedValue P c j t) '' Set.Icc (Int.ceil (x j)) (u : ℤ))
      (fixedValue P c j (Int.ceil (x j))) := by
  have hright_subset_parent :
      feasibleSet P j (rightSplit (Int.ceil (x j))) ⊆ P := by
    intro y hy
    exact (mem_feasibleSet_iff.1 hy).1
  have hBright :
      BddAbove ((((↑) : ℝ → WithBot ℝ) ''
        linear_objective_values
          (feasibleSet P j (rightSplit (Int.ceil (x j)))) c)) := by
    exact LinearObjective.bddAbove_liftedValues_of_subset_of_optimalPoint hright_subset_parent hx
  refine ⟨?_, ?_⟩
  · -- The ceiling index belongs to the right discrete index range by the upper bound hypothesis.
    refine ⟨Int.ceil (x j), ?_, rfl⟩
    constructor
    · exact le_rfl
    · exact Int.ceil_le.mpr hx_le_u
  · -- Every larger equality branch is contained in the ceiling right split,
    -- so its value is smaller.
    intro z hz
    rcases hz with ⟨t, ht, rfl⟩
    have hfixed_subset_right :
        feasibleSet P j (fixed t) ⊆
          feasibleSet P j (rightSplit (Int.ceil (x j))) := by
      intro y hy
      have hy_fixed : y ∈ P ∧ y j = t := by
        simpa [mem_feasibleSet_iff] using hy
      have ht_real : (Int.ceil (x j) : ℝ) ≤ t := by
        exact_mod_cast ht.1
      refine (mem_feasibleSet_iff).2 ?_
      constructor
      · exact hy_fixed.1
      · simpa [SingleIntegerBranchNode.allows_rightSplit_iff, hy_fixed.2] using ht_real
    calc
      fixedValue P c j t ≤
          rightSplitValue P c j (Int.ceil (x j)) := by
            simpa [rightSplitValue, fixedValue,
              value] using
              LinearObjective.valueWithBot_mono hfixed_subset_right hBright
      _ = fixedValue P c j (Int.ceil (x j)) := by
            exact rightSplitValue_eq_fixedCeilValue hP hx hfrac

/-- For a fractional nonnegative coordinate of a maximizer on a convex feasible set, the
floor equality branch value equals the supremum of the equality-branch values for integer
indices between zero and the floor, inclusive. -/
theorem fixedFloorValue_eq_sSup
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    {j : Fin n}
    (hP : Convex ℝ P)
    (hx : IsNodeOptimalPoint P c x)
    (hx_nonneg : 0 ≤ x j)
    (hfrac : Int.fract (x j) ≠ 0) :
    fixedValue P c j (Int.floor (x j)) =
      sSup
        ((fun t : ℤ ↦ fixedValue P c j t) ''
          Set.Icc (0 : ℤ) (Int.floor (x j))) := by
  -- Reduce the discrete supremum to the verified greatest-element statement at the floor branch.
  simpa using
    (isGreatest_fixedFloorValue hP hx hx_nonneg hfrac).csSup_eq.symm

/-- For a fractional coordinate of a maximizer on a convex feasible set with `x j ≤ u`, the
ceiling equality branch value equals the supremum of the equality-branch values for integer
indices between the ceiling and `u`, inclusive. -/
theorem fixedCeilValue_eq_sSup
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    {j : Fin n}
    {u : ℕ}
    (hP : Convex ℝ P)
    (hx : IsNodeOptimalPoint P c x)
    (hx_le_u : x j ≤ u)
    (hfrac : Int.fract (x j) ≠ 0) :
    fixedValue P c j (Int.ceil (x j)) =
      sSup
        ((fun t : ℤ ↦ fixedValue P c j t) ''
          Set.Icc (Int.ceil (x j)) (u : ℤ)) := by
  -- Reduce the discrete supremum to the verified greatest-element statement at the ceiling branch.
  simpa using
    (isGreatest_fixedCeilValue hP hx hx_le_u hfrac).csSup_eq.symm

/-- At a fractional coordinate of a maximizer on a convex feasible set with `0 ≤ x j ≤ u`,
the larger of the ordinary floor and ceiling split values equals the larger of the
corresponding equality-branch values. -/
theorem max_splitValues_eq_max_fixedValues
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    {j : Fin n}
    {u : ℕ}
    (hP : Convex ℝ P)
    (hx : IsNodeOptimalPoint P c x)
    (hx_nonneg : 0 ≤ x j)
    (hx_le_u : x j ≤ u)
    (hfrac : Int.fract (x j) ≠ 0) :
    max
        (leftSplitValue P c j (Int.floor (x j)))
        (rightSplitValue P c j (Int.ceil (x j))) =
      max
        (fixedValue P c j (Int.floor (x j)))
        (fixedValue P c j (Int.ceil (x j))) := by
  let _ := hx_nonneg
  let _ := hx_le_u
  -- Rewrite the preferred split-branch bounds to the corresponding equality-branch bounds.
  rw [leftSplitValue_eq_fixedFloorValue hP hx hfrac]
  rw [rightSplitValue_eq_fixedCeilValue hP hx hfrac]

end CoordinateBranching
