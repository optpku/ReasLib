/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LinearProgramming.CappedSimplex
public import ReasLib.Analysis.Convex.Subgradient
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear programming relaxation of facility location

For a fixed fractional opening vector, each customer solves a capped simplex assignment
problem. The fixed-opening value is the supremum of total assignment profit minus
opening costs. An optimal assignment dual solution gives an affine upper bound that
is tight at the chosen opening vector, so its slope is a supergradient.

With at least one customer and one facility, maximizing the fixed-opening value over
opening vectors gives the same value as the full LP relaxation.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 8.5.
-/

@[expose] public section

open scoped BigOperators

open ReasLib.Analysis.Convex

noncomputable section

namespace UncapacitatedFacilityLocation.Relaxation

variable {m n : ℕ}

/-- The set of opening vectors `S = {x ∈ [0,1]^n | ∑_j x_j ≥ 1}`. -/
def openingDomain : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ 1 ≤ ∑ j, x j}

/-- Membership in `openingDomain` means precisely that every
coordinate lies in `[0,1]` and the coordinates sum to at least `1`. -/
theorem mem_openingDomain_iff
    {x : Fin n → ℝ} :
    x ∈ openingDomain ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ 1 ≤ ∑ j, x j :=
  Iff.rfl

/-- The assignment vectors `y` feasible for a fixed opening vector `x`: each customer `i` is fully
assigned, the assignment variables are nonnegative, and they satisfy the linking bounds
`y_ij ≤ x_j`. -/
def assignmentFeasibleSet
    (x : Fin n → ℝ) : Set (Fin m → Fin n → ℝ) :=
  {y |
    (∀ i, ∑ j, y i j = 1) ∧
      (∀ i j, 0 ≤ y i j) ∧
      (∀ i j, y i j ≤ x j)}

/-- Membership in `assignmentFeasibleSet x` expands to the row
sum equations, nonnegativity, and linking inequalities `y_ij ≤ x_j`. -/
theorem mem_assignmentFeasibleSet_iff
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ} :
    y ∈ assignmentFeasibleSet x ↔
      (∀ i, ∑ j, y i j = 1) ∧
        (∀ i j, 0 ≤ y i j) ∧
        (∀ i j, y i j ≤ x j) :=
  Iff.rfl

/-- The LP-relaxation feasible set consists of assignment equations,
nonnegativity, linking inequalities, and opening-vector box constraints. -/
def lpFeasibleSet : Set ((Fin m → Fin n → ℝ) × (Fin n → ℝ)) :=
  {xy |
    (∀ i, ∑ j, xy.1 i j = 1) ∧
      (∀ i j, 0 ≤ xy.1 i j) ∧
      (∀ i j, xy.1 i j ≤ xy.2 j) ∧
      (∀ j, 0 ≤ xy.2 j) ∧
      (∀ j, xy.2 j ≤ 1)}

/-- Membership in `lpFeasibleSet` unfolds to the
assignment equations, nonnegativity, linking inequalities, and box constraints. -/
theorem mem_lpFeasibleSet_iff
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)} :
    xy ∈ lpFeasibleSet ↔
      (∀ i, ∑ j, xy.1 i j = 1) ∧
        (∀ i j, 0 ≤ xy.1 i j) ∧
        (∀ i j, xy.1 i j ≤ xy.2 j) ∧
        (∀ j, 0 ≤ xy.2 j) ∧
        (∀ j, xy.2 j ≤ 1) :=
  Iff.rfl

/-- The LP objective is `∑_{i,j} c_ij y_ij - ∑_j f_j x_j` on a pair
`(y, x)`. -/
def objective
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∑ i, ∑ j, c i j * xy.1 i j) - ∑ j, f j * xy.2 j

/-- Evaluating `objective` on `(y, x)` recovers the
displayed objective formula. -/
theorem objective_mk
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (y : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) :
    objective c f (y, x) =
      (∑ i, ∑ j, c i j * y i j) - ∑ j, f j * x j :=
  rfl

/-- The objective value `∑_{i,j} c_ij y_ij - ∑_j f_j x_j` for a fixed opening vector `x` and a
feasible assignment vector `y`. -/
abbrev openingObjective
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (x : Fin n → ℝ)
  (y : Fin m → Fin n → ℝ) : ℝ :=
  objective c f (y, x)

/-- The fixed-opening value `z(x)` is the real supremum of the objective over feasible assignments at `x`. -/
def openingValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  sSup
    ((fun y : Fin m → Fin n → ℝ ↦
        openingObjective c f x y) ''
      assignmentFeasibleSet x)

/-- Unfolding `openingValue c f x` recovers the displayed
supremum formula for the value function `z(x)`. -/
theorem openingValue_eq_sSup
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (x : Fin n → ℝ) :
    openingValue c f x =
      sSup
        ((fun y : Fin m → Fin n → ℝ ↦
            openingObjective c f x y) ''
          assignmentFeasibleSet x) :=
  rfl

/-- A pair `(u,v)` is feasible for the dual linear program associated with `z(x)` when the
linking multipliers are nonnegative and the dual covering inequalities `v_i + u_ij ≥ c_ij` hold
for all customers `i` and facilities `j`. -/
def IsDualFeasible
    (c : Fin m → Fin n → ℝ)
    (u : Fin m → Fin n → ℝ)
    (v : Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ u i j) ∧
    (∀ i j, c i j ≤ v i + u i j)

/-- The dual objective corresponding to the value function `z(x)`: the affine function of `x`
obtained from a dual-feasible pair `(u,v)`. -/
def dualObjective
    (f : Fin n → ℝ)
    (x : Fin n → ℝ)
    (u : Fin m → Fin n → ℝ)
    (v : Fin m → ℝ) : ℝ :=
  (∑ i, v i) + ∑ j, ((∑ i, u i j) - f j) * x j

/-- `IsDualOptimal c f x u v` means that `(u,v)` is feasible for
the dual of `z(x)` and minimizes the dual objective at the chosen opening vector `x`. -/
def IsDualOptimal
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (x : Fin n → ℝ)
    (u : Fin m → Fin n → ℝ)
    (v : Fin m → ℝ) : Prop :=
  IsDualFeasible c u v ∧
    ∀ u' : Fin m → Fin n → ℝ, ∀ v' : Fin m → ℝ,
      IsDualFeasible c u' v' →
        dualObjective f x u v ≤
          dualObjective f x u' v'

/-- An optimal opening-dual solution is, in particular, dual feasible. -/
theorem IsDualOptimal.feasible
    {c : Fin m → Fin n → ℝ}
    {f : Fin n → ℝ}
    {x : Fin n → ℝ}
    {u : Fin m → Fin n → ℝ}
    {v : Fin m → ℝ}
    (huv : IsDualOptimal c f x u v) :
    IsDualFeasible c u v :=
  huv.1

/-- The dual multipliers induce the candidate subgradient whose `j`-th coordinate is
`∑_i u_ij - f_j`. -/
def dualSlope
    (f : Fin n → ℝ)
    (u : Fin m → Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ (∑ i, u i j) - f j

/-- Evaluating `dualSlope f u` at coordinate `j` gives the coordinate
formula `∑_i u_ij - f_j`. -/
theorem dualSlope_apply
    (f : Fin n → ℝ)
    (u : Fin m → Fin n → ℝ)
    (j : Fin n) :
    dualSlope f u j = (∑ i, u i j) - f j :=
  rfl

/-- Every opening vector `x ∈ S` admits a normalized feasible
assignment obtained by distributing each customer's unit mass proportionally to the openings. -/
lemma assignmentFeasibleSet_nonempty
    {x : Fin n → ℝ}
    (hx : x ∈ openingDomain) :
    Set.Nonempty (assignmentFeasibleSet (m := m) x) := by
  rcases (mem_openingDomain_iff.mp hx) with ⟨hxbox, hsum⟩
  let total : ℝ := ∑ j, x j
  have htotal_pos : 0 < total := by
    -- The domain condition `1 ≤ ∑ j, x j` supplies a positive normalizing denominator.
    exact lt_of_lt_of_le zero_lt_one hsum
  have htotal_ne : total ≠ 0 := ne_of_gt htotal_pos
  refine ⟨fun _ j ↦ x j / total, ?_⟩
  rw [mem_assignmentFeasibleSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    -- The normalized row sums equal `1`.
    calc
      ∑ j, x j / total = (∑ j, x j) / total := by
        rw [Finset.sum_div]
      _ = 1 := by
        simp [total, htotal_ne]
  · intro i j
    -- Nonnegativity is inherited from the opening vector.
    exact div_nonneg (hxbox j).1 (le_of_lt htotal_pos)
  · intro i j
    -- Since `total ≥ 1`, dividing by `total` can only decrease the nonnegative coordinate `x j`.
    have hxj_nonneg : 0 ≤ x j := (hxbox j).1
    simpa [total] using div_le_self hxj_nonneg hsum

/-- Every feasible opening-objective value is bounded above by a crude
absolute-value constant depending only on `c` and `f`. -/
private lemma openingObjective_le_absBound
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ openingDomain)
    {y : Fin m → Fin n → ℝ}
    (hy : y ∈ assignmentFeasibleSet x) :
    openingObjective c f x y ≤
      (∑ i, ∑ j, |c i j|) + ∑ j, |f j| := by
  rcases (mem_openingDomain_iff.mp hx) with ⟨hxbox, _⟩
  rcases (mem_assignmentFeasibleSet_iff.mp hy) with
    ⟨_, hyNonneg, hyLeX⟩
  have hyLeOne : ∀ i j, y i j ≤ 1 := by
    intro i j
    exact le_trans (hyLeX i j) (hxbox j).2
  have hassign :
      ∑ i, ∑ j, c i j * y i j ≤ ∑ i, ∑ j, |c i j| := by
    -- Each assignment term is controlled by the absolute value of its coefficient.
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmul :
        |c i j * y i j| ≤ |c i j| := by
      calc
        |c i j * y i j| = |c i j| * |y i j| := by
          rw [abs_mul]
        _ = |c i j| * y i j := by
          rw [abs_of_nonneg (hyNonneg i j)]
        _ ≤ |c i j| * 1 := by
          gcongr
          exact hyLeOne i j
        _ = |c i j| := by ring
    exact le_trans (le_abs_self _) hmul
  have hcost :
      -∑ j, f j * x j ≤ ∑ j, |f j| := by
    -- The opening-cost correction is controlled termwise by `|f j|` because `0 ≤ x j ≤ 1`.
    calc
      -∑ j, f j * x j = ∑ j, -(f j * x j) := by
        rw [Finset.sum_neg_distrib]
      _ ≤ ∑ j, |f j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hmul :
            |f j * x j| ≤ |f j| := by
          calc
            |f j * x j| = |f j| * |x j| := by
              rw [abs_mul]
            _ = |f j| * x j := by
              rw [abs_of_nonneg (hxbox j).1]
            _ ≤ |f j| * 1 := by
              gcongr
              exact (hxbox j).2
            _ = |f j| := by ring
        exact le_trans (neg_le_abs _) hmul
  -- Combine the assignment and opening-cost bounds into the claimed objective bound.
  change objective c f (y, x) ≤
    (∑ i, ∑ j, |c i j|) + ∑ j, |f j|
  rw [objective_mk]
  calc
    (∑ i, ∑ j, c i j * y i j) - ∑ j, f j * x j
        = (∑ i, ∑ j, c i j * y i j) + (-∑ j, f j * x j) := by
            ring
    _ ≤ (∑ i, ∑ j, |c i j|) + ∑ j, |f j| := add_le_add hassign hcost

/-- Every LP-feasible pair with at least one customer has its opening
component in the  domain `S`. -/
lemma opening_mem_of_mem_lpFeasibleSet
    (hm : 0 < m)
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)}
    (hxy : xy ∈ lpFeasibleSet) :
    xy.2 ∈ openingDomain := by
  rcases (mem_lpFeasibleSet_iff.mp hxy) with
    ⟨hrow, _, hyLeX, hxNonneg, hxLeOne⟩
  let i0 : Fin m := ⟨0, hm⟩
  have hsum_le : ∑ j, xy.1 i0 j ≤ ∑ j, xy.2 j := by
    exact Finset.sum_le_sum fun j _ ↦ hyLeX i0 j
  have hsum_ge_one : 1 ≤ ∑ j, xy.2 j := by
    -- The row-sum equality for any existing customer forces the opening vector into `S`.
    calc
      1 = ∑ j, xy.1 i0 j := by
        symm
        exact hrow i0
      _ ≤ ∑ j, xy.2 j := hsum_le
  exact (mem_openingDomain_iff.mpr
    ⟨fun j ↦ ⟨hxNonneg j, hxLeOne j⟩, hsum_ge_one⟩)

/-- The opening domain `S` is convex, since the box constraints and the
lower bound on `∑ j, x j` are both preserved by convex combinations. -/
lemma convex_openingDomain :
    Convex ℝ (openingDomain (n := n)) := by
  intro x hx y hy a b ha hb hab
  rw [mem_openingDomain_iff] at hx hy
  rw [mem_openingDomain_iff]
  rcases hx with ⟨hxbox, hxsum⟩
  rcases hy with ⟨hybox, hysum⟩
  refine ⟨?_, ?_⟩
  · intro j
    rcases hxbox j with ⟨hxj0, hxj1⟩
    rcases hybox j with ⟨hyj0, hyj1⟩
    constructor
    · -- Each coordinate stays nonnegative under a nonnegative convex combination.
      change 0 ≤ a * x j + b * y j
      nlinarith
    · -- Each coordinate stays at most `1` for the same reason.
      change a * x j + b * y j ≤ 1
      nlinarith
  · -- The total opening mass stays at least `1`.
    have hsum_combo :
        ∑ j, (a • x + b • y) j = a * ∑ j, x j + b * ∑ j, y j := by
      simp [Pi.smul_apply, Finset.mul_sum, Finset.sum_add_distrib]
    rw [show (a • x + b • y) = fun j ↦ a * x j + b * y j by
      funext j
      simp [Pi.smul_apply]]
    calc
      1 = a * 1 + b * 1 := by nlinarith
      _ ≤ a * ∑ j, x j + b * ∑ j, y j := by
        gcongr
      _ = ∑ j, (a * x j + b * y j) := by
        simpa [Pi.smul_apply] using hsum_combo.symm

/-- Feasible assignments are closed under convex combinations when the
opening vectors are convex-combined in the same way. -/
lemma combo_mem_assignmentFeasibleSet
    {x₁ x₂ : Fin n → ℝ}
    {y₁ y₂ : Fin m → Fin n → ℝ}
    {a b : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hab : a + b = 1)
    (hy₁ : y₁ ∈ assignmentFeasibleSet x₁)
    (hy₂ : y₂ ∈ assignmentFeasibleSet x₂) :
    (fun i j ↦ a * y₁ i j + b * y₂ i j) ∈
      assignmentFeasibleSet
        (fun j ↦ a * x₁ j + b * x₂ j) := by
  rw [mem_assignmentFeasibleSet_iff] at hy₁ hy₂ ⊢
  rcases hy₁ with ⟨hrow₁, hnonneg₁, hlink₁⟩
  rcases hy₂ with ⟨hrow₂, hnonneg₂, hlink₂⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    -- The row-sum equations are preserved by linearity.
    calc
      ∑ j, (a * y₁ i j + b * y₂ i j)
          = a * ∑ j, y₁ i j + b * ∑ j, y₂ i j := by
              simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = 1 := by rw [hrow₁ i, hrow₂ i]; nlinarith
  · intro i j
    -- Nonnegativity is preserved coordinatewise.
    nlinarith [hnonneg₁ i j, hnonneg₂ i j]
  · intro i j
    -- The linking inequalities are preserved coordinatewise.
    nlinarith [hlink₁ i j, hlink₂ i j]

/-- The opening objective is affine in `(y, x)`, so evaluating it on a
common convex combination splits into the same convex combination of objective values. -/
lemma openingObjective_combo
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (x₁ x₂ : Fin n → ℝ)
    (y₁ y₂ : Fin m → Fin n → ℝ)
    (a b : ℝ) :
    openingObjective c f
      (fun j ↦ a * x₁ j + b * x₂ j)
      (fun i j ↦ a * y₁ i j + b * y₂ i j) =
      a * openingObjective c f x₁ y₁ +
        b * openingObjective c f x₂ y₂ := by
  -- Expand the objective and distribute the sums across the convex combination.
  simp [openingObjective,
    objective_mk, Finset.sum_add_distrib, Finset.mul_sum,
    mul_add, sub_eq_add_neg, mul_left_comm]
  ring

/-- Every dual-feasible pair `(u,v)` gives a global affine upper bound
on the opening value function at the chosen opening vector `x`. -/
lemma openingValue_le_dualObjective
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ openingDomain)
    {u : Fin m → Fin n → ℝ}
    {v : Fin m → ℝ}
    (huv : IsDualFeasible c u v) :
    openingValue c f x ≤
      dualObjective f x u v := by
  rcases assignmentFeasibleSet_nonempty (m := m) hx with ⟨y₀, hy₀⟩
  let imageSet : Set ℝ :=
    ((fun y : Fin m → Fin n → ℝ ↦
        openingObjective c f x y) ''
      assignmentFeasibleSet x)
  have hImageNonempty : imageSet.Nonempty := by
    exact ⟨openingObjective c f x y₀, ⟨y₀, hy₀, rfl⟩⟩
  rw [openingValue_eq_sSup]
  refine csSup_le hImageNonempty ?_
  rintro _ ⟨y, hy, rfl⟩
  rcases huv with ⟨huNonneg, hcover⟩
  rcases (mem_assignmentFeasibleSet_iff.mp hy) with
    ⟨hrow, hyNonneg, hyLeX⟩
  have hcoeff :
      ∑ i, ∑ j, c i j * y i j ≤ ∑ i, ∑ j, (v i + u i j) * y i j := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hcover i j) (hyNonneg i j)
  have hvRows :
      ∑ i, ∑ j, v i * y i j = ∑ i, v i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← Finset.mul_sum, hrow i]
    ring
  have huRows :
      ∑ i, ∑ j, u i j * y i j ≤ ∑ j, (∑ i, u i j) * x j := by
    calc
      ∑ i, ∑ j, u i j * y i j = ∑ j, ∑ i, u i j * y i j := by
        rw [Finset.sum_comm]
      _ ≤ ∑ j, ∑ i, u i j * x j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hyLeX i j) (huNonneg i j)
      _ = ∑ j, (∑ i, u i j) * x j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [← Finset.sum_mul]
  have hsplit :
      ∑ i, ∑ j, (v i + u i j) * y i j =
        (∑ i, v i) + ∑ i, ∑ j, u i j * y i j := by
    calc
      ∑ i, ∑ j, (v i + u i j) * y i j
          = ∑ i, (∑ j, v i * y i j + ∑ j, u i j * y i j) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp_rw [add_mul]
              rw [Finset.sum_add_distrib]
      _ = (∑ i, ∑ j, v i * y i j) + ∑ i, ∑ j, u i j * y i j := by
            rw [Finset.sum_add_distrib]
      _ = (∑ i, v i) + ∑ i, ∑ j, u i j * y i j := by
            rw [hvRows]
  change objective c f (y, x) ≤
    dualObjective f x u v
  rw [objective_mk]
  calc
    (∑ i, ∑ j, c i j * y i j) - ∑ j, f j * x j
        ≤ (∑ i, ∑ j, (v i + u i j) * y i j) - ∑ j, f j * x j := by
            exact sub_le_sub_right hcoeff _
    _ = (∑ i, v i) + ∑ i, ∑ j, u i j * y i j - ∑ j, f j * x j := by
          rw [hsplit]
    _ ≤ (∑ i, v i) + ∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j := by
          gcongr
    _ = dualObjective f x u v := by
          have hassoc :
              (∑ i, v i) + ∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j =
                (∑ i, v i) + (∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j) := by
            ring
          have hsum :
              ∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j =
                ∑ j, (((∑ i, u i j) - f j) * x j) := by
            calc
              ∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j
                  = ∑ j, (∑ i, u i j) * x j + ∑ j, -(f j * x j) := by
                      rw [sub_eq_add_neg, Finset.sum_neg_distrib]
              _ = ∑ j, (((∑ i, u i j) * x j) + -(f j * x j)) := by
                    rw [← Finset.sum_add_distrib]
              _ = ∑ j, (((∑ i, u i j) - f j) * x j) := by
                    refine Finset.sum_congr rfl ?_
                    intro j hj
                    ring
          calc
            (∑ i, v i) + ∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j
                = (∑ i, v i) + (∑ j, (((∑ i, u i j) - f j) * x j)) := by
                    rw [hassoc, hsum]
            _ = dualObjective f x u v := by
                  rfl

/-- Replacing one customer row changes the global dual objective by
replacing exactly that row's contribution. -/
private lemma openingDualObjective_updateRow
    (f : Fin n → ℝ)
    {x : Fin n → ℝ}
    (u : Fin m → Fin n → ℝ)
    (v : Fin m → ℝ)
    (i : Fin m)
    (uRow : Fin n → ℝ)
    (vRow : ℝ) :
    dualObjective f x
      (Function.update u i uRow)
      (Function.update v i vRow) =
      dualObjective f x u v -
        CappedSimplexLP.dualObjective x (fun j ↦ u i j) (v i) +
          CappedSimplexLP.dualObjective x uRow vRow := by
  let eraseRows : Finset (Fin m) := Finset.univ.erase i
  let eraseColumnSum : Fin n → ℝ := fun j ↦ eraseRows.sum (fun k ↦ u k j)
  have hVsplit :
      (∑ k : Fin m, v k) = eraseRows.sum (fun k ↦ v k) + v i := by
    dsimp [eraseRows]
    exact (Finset.sum_erase_add (s := Finset.univ) (f := fun k : Fin m ↦ v k)
      (Finset.mem_univ i)).symm
  have hVupdateErase :
      (∑ k : Fin m, Function.update v i vRow k) = eraseRows.sum (fun k ↦ v k) + vRow := by
    calc
      ∑ k : Fin m, Function.update v i vRow k =
          eraseRows.sum (fun k ↦ Function.update v i vRow k) + Function.update v i vRow i := by
            dsimp [eraseRows]
            exact (Finset.sum_erase_add (s := Finset.univ)
              (f := fun k : Fin m ↦ Function.update v i vRow k) (Finset.mem_univ i)).symm
      _ = eraseRows.sum (fun k ↦ v k) + vRow := by
            congr 1
            · refine Finset.sum_congr rfl ?_
              intro k hk
              have hk' : k ∈ Finset.univ.erase i := by
                simpa [eraseRows] using hk
              have hkne : k ≠ i := (Finset.mem_erase.mp hk').1
              simp [Function.update, hkne]
            · simp [Function.update]
  have hVupdate :
      (∑ k : Fin m, Function.update v i vRow k) = ∑ k : Fin m, v k - v i + vRow := by
    calc
      (∑ k : Fin m, Function.update v i vRow k) = eraseRows.sum (fun k ↦ v k) + vRow :=
        hVupdateErase
      _ = ∑ k : Fin m, v k - v i + vRow := by
            linarith [hVsplit]
  have hUold :
      ∀ j : Fin n, (∑ k : Fin m, u k j) = eraseColumnSum j + u i j := by
    intro j
    dsimp [eraseColumnSum, eraseRows]
    exact (Finset.sum_erase_add (s := Finset.univ)
      (f := fun k : Fin m ↦ u k j) (Finset.mem_univ i)).symm
  have hUupdateErase :
      ∀ j : Fin n, (∑ k : Fin m, Function.update u i uRow k j) = eraseColumnSum j + uRow j := by
    intro j
    calc
      ∑ k : Fin m, Function.update u i uRow k j =
          eraseRows.sum (fun k ↦ Function.update u i uRow k j) +
            Function.update u i uRow i j := by
            dsimp [eraseRows]
            exact (Finset.sum_erase_add (s := Finset.univ)
              (f := fun k : Fin m ↦ Function.update u i uRow k j) (Finset.mem_univ i)).symm
      _ = eraseColumnSum j + uRow j := by
            dsimp [eraseColumnSum]
            congr 1
            · refine Finset.sum_congr rfl ?_
              intro k hk
              have hk' : k ∈ Finset.univ.erase i := by
                simpa [eraseRows] using hk
              have hkne : k ≠ i := (Finset.mem_erase.mp hk').1
              simp [Function.update, hkne]
            · simp [Function.update]
  have hUupdate :
      ∀ j : Fin n, (∑ k : Fin m, Function.update u i uRow k j) =
        ∑ k : Fin m, u k j - u i j + uRow j := by
    intro j
    calc
      (∑ k : Fin m, Function.update u i uRow k j) = eraseColumnSum j + uRow j := hUupdateErase j
      _ = ∑ k : Fin m, u k j - u i j + uRow j := by
            linarith [hUold j]
  have hObjOld :
      ∑ j : Fin n, ((∑ k : Fin m, u k j) - f j) * x j =
        ∑ j : Fin n, ((eraseColumnSum j + u i j - f j) * x j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hUold j]
  have hObjUpdate :
      ∑ j : Fin n, ((∑ k : Fin m, Function.update u i uRow k j) - f j) * x j =
        ∑ j : Fin n, ((eraseColumnSum j + uRow j - f j) * x j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hUupdate j, hUold j]
    ring
  have hObjReplace :
      ∑ j : Fin n, ((eraseColumnSum j + uRow j - f j) * x j) =
        ∑ j : Fin n, ((eraseColumnSum j + u i j - f j) * x j) -
          ∑ j : Fin n, u i j * x j + ∑ j : Fin n, uRow j * x j := by
    have hNegSum :
        ∑ j : Fin n, -u i j * x j = -∑ j : Fin n, u i j * x j := by
      calc
        ∑ j : Fin n, -u i j * x j = ∑ j : Fin n, -(u i j * x j) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
        _ = -∑ j : Fin n, u i j * x j := by
              rw [Finset.sum_neg_distrib]
    calc
      ∑ j : Fin n, ((eraseColumnSum j + uRow j - f j) * x j)
          =
            ∑ j : Fin n,
              (((eraseColumnSum j + u i j - f j) * x j) - u i j * x j + uRow j * x j) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
      _ = ∑ j : Fin n, ((eraseColumnSum j + u i j - f j) * x j) +
            ∑ j : Fin n, (-u i j * x j + uRow j * x j) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
      _ = ∑ j : Fin n, ((eraseColumnSum j + u i j - f j) * x j) +
            (∑ j : Fin n, -u i j * x j + ∑ j : Fin n, uRow j * x j) := by
              rw [Finset.sum_add_distrib]
      _ = ∑ j : Fin n, ((eraseColumnSum j + u i j - f j) * x j) -
            ∑ j : Fin n, u i j * x j + ∑ j : Fin n, uRow j * x j := by
              rw [hNegSum]
              ring
  unfold dualObjective CappedSimplexLP.dualObjective
  rw [hVupdate, hObjUpdate, hObjOld, hObjReplace]
  -- After isolating the replaced row in the outer sum and column sums, the
  -- remainder is ring algebra.
  ring

/-- Global optimality of `(u,v)` implies rowwise optimality when only
one customer row is replaced. -/
lemma IsDualOptimal.row_optimal
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    {x : Fin n → ℝ}
    {u : Fin m → Fin n → ℝ}
    {v : Fin m → ℝ}
    (huv : IsDualOptimal c f x u v)
    (i : Fin m) :
    ∀ {uRow : Fin n → ℝ} {vRow : ℝ},
      CappedSimplexLP.IsDualFeasible (fun j ↦ c i j) uRow vRow →
        CappedSimplexLP.dualObjective x (fun j ↦ u i j) (v i) ≤
          CappedSimplexLP.dualObjective x uRow vRow := by
  intro uRow vRow hRowFeasible
  let u' : Fin m → Fin n → ℝ := Function.update u i uRow
  let v' : Fin m → ℝ := Function.update v i vRow
  have hfeasible' : IsDualFeasible c u' v' := by
    refine ⟨?_, ?_⟩
    · intro i' j
      by_cases hi' : i' = i
      · subst hi'
        simpa [u', Function.update] using hRowFeasible.1 j
      · simpa [u', Function.update, hi'] using huv.feasible.1 i' j
    · intro i' j
      by_cases hi' : i' = i
      · subst hi'
        simpa [u', v', Function.update] using hRowFeasible.2 j
      · simpa [u', v', Function.update, hi'] using huv.feasible.2 i' j
  have hoptGlobal :
      dualObjective f x u v ≤
        dualObjective f x u' v' :=
    huv.2 u' v' hfeasible'
  have hold :
      dualObjective f x u v =
        dualObjective f x u v -
          CappedSimplexLP.dualObjective x (fun j ↦ u i j) (v i) +
            CappedSimplexLP.dualObjective x (fun j ↦ u i j) (v i) := by
    ring
  rw [openingDualObjective_updateRow (m := m) (n := n) f u v i uRow vRow] at hoptGlobal
  -- Replacing only row `i` turns global optimality into the desired rowwise optimality inequality.
  linarith [hold]

/-- Rowwise strong duality produces a feasible row assignment attaining
the value of any optimal row dual pair. -/
lemma exists_rowAssignment_eq_rowDualObjective_of_optimalDual
    {x : Fin n → ℝ}
    (hx : x ∈ openingDomain)
    (r : Fin n → ℝ)
    {u : Fin n → ℝ}
    {v : ℝ}
    (hOptimal :
      ∀ {uRow : Fin n → ℝ} {vRow : ℝ},
        CappedSimplexLP.IsDualFeasible r uRow vRow →
          CappedSimplexLP.dualObjective x u v ≤ CappedSimplexLP.dualObjective x uRow vRow)
    (hFeasible : CappedSimplexLP.IsDualFeasible r u v) :
    ∃ y : Fin n → ℝ,
      (∑ j, y j = 1) ∧
        (∀ j, 0 ≤ y j) ∧
        (∀ j, y j ≤ x j) ∧
        (∑ j, r j * y j = CappedSimplexLP.dualObjective x u v) := by
  obtain ⟨y, hy⟩ := assignmentFeasibleSet_nonempty (m := 1) hx
  obtain ⟨hsum, hnonneg, hlink⟩ := mem_assignmentFeasibleSet_iff.mp hy
  exact CappedSimplexLP.exists_primal_eq_dualObjective_of_optimal
    ⟨y 0, hsum 0, hnonneg 0, hlink 0⟩ r hOptimal hFeasible

/-- If each customer row objective matches the corresponding row dual
value, then the assembled opening objective equals the global dual objective. -/
private lemma openingObjective_eq_dualObjective_of_rowEqualities
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ}
    {u : Fin m → Fin n → ℝ}
    {v : Fin m → ℝ}
    (hrow :
      ∀ i, ∑ j, c i j * y i j = v i + ∑ j, u i j * x j) :
    openingObjective c f x y =
      dualObjective f x u v := by
  have hrows :
      ∑ i, ∑ j, c i j * y i j = ∑ i, (v i + ∑ j, u i j * x j) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact hrow i
  have huRows :
      ∑ i, ∑ j, u i j * x j = ∑ j, (∑ i, u i j) * x j := by
    calc
      ∑ i, ∑ j, u i j * x j = ∑ j, ∑ i, u i j * x j := by
        rw [Finset.sum_comm]
      _ = ∑ j, (∑ i, u i j) * x j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [← Finset.sum_mul]
  change objective c f (y, x) =
    dualObjective f x u v
  rw [objective_mk]
  calc
    (∑ i, ∑ j, c i j * y i j) - ∑ j, f j * x j
        = (∑ i, (v i + ∑ j, u i j * x j)) - ∑ j, f j * x j := by
            rw [hrows]
    _ = (∑ i, v i) + ∑ i, ∑ j, u i j * x j - ∑ j, f j * x j := by
          rw [Finset.sum_add_distrib]
    _ = (∑ i, v i) + ∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j := by
          rw [huRows]
    _ = dualObjective f x u v := by
          have hassoc :
              (∑ i, v i) + ∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j =
                (∑ i, v i) + (∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j) := by
            ring
          have hsum :
              ∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j =
                ∑ j, (((∑ i, u i j) - f j) * x j) := by
            calc
              ∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j
                  = ∑ j, (∑ i, u i j) * x j + ∑ j, -(f j * x j) := by
                      rw [sub_eq_add_neg, Finset.sum_neg_distrib]
              _ = ∑ j, (((∑ i, u i j) * x j) + -(f j * x j)) := by
                    rw [← Finset.sum_add_distrib]
              _ = ∑ j, (((∑ i, u i j) - f j) * x j) := by
                    refine Finset.sum_congr rfl ?_
                    intro j hj
                    ring
          calc
            (∑ i, v i) + ∑ j, (∑ i, u i j) * x j - ∑ j, f j * x j
                = (∑ i, v i) + ∑ j, (((∑ i, u i j) - f j) * x j) := by
                    rw [hassoc, hsum]
            _ = dualObjective f x u v := by
                  rfl

/-- At an opening vector `x ∈ S`, an optimal dual pair `(u,v)` must
attain the opening value, i.e. the weak-duality upper bound is tight. -/
lemma openingValue_eq_dualObjective
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ openingDomain)
    {u : Fin m → Fin n → ℝ}
    {v : Fin m → ℝ}
    (huv : IsDualOptimal c f x u v) :
    openingValue c f x =
      dualObjective f x u v := by
  classical
  have hRowWitness :
      ∀ i : Fin m,
        ∃ yRow : Fin n → ℝ,
          (∑ j, yRow j = 1) ∧
            (∀ j, 0 ≤ yRow j) ∧
            (∀ j, yRow j ≤ x j) ∧
            (∑ j, c i j * yRow j =
              CappedSimplexLP.dualObjective x (fun j ↦ u i j) (v i)) := by
    intro i
    have hRowFeasible :
        CappedSimplexLP.IsDualFeasible (fun j ↦ c i j) (fun j ↦ u i j) (v i) := by
      exact ⟨fun j ↦ huv.feasible.1 i j, fun j ↦ huv.feasible.2 i j⟩
    have hRowOptimal :
        ∀ {uRow : Fin n → ℝ} {vRow : ℝ},
          CappedSimplexLP.IsDualFeasible (fun j ↦ c i j) uRow vRow →
            CappedSimplexLP.dualObjective x (fun j ↦ u i j) (v i) ≤
              CappedSimplexLP.dualObjective x uRow vRow :=
      IsDualOptimal.row_optimal (m := m) (n := n) c f huv i
    exact exists_rowAssignment_eq_rowDualObjective_of_optimalDual
      (n := n) hx (fun j ↦ c i j) hRowOptimal hRowFeasible
  choose y hsum hnonneg hlink hrowEq using hRowWitness
  have hyFeasible : y ∈ assignmentFeasibleSet x := by
    rw [mem_assignmentFeasibleSet_iff]
    exact ⟨hsum, hnonneg, hlink⟩
  have hrowObjective :
      ∀ i, ∑ j, c i j * y i j = v i + ∑ j, u i j * x j := by
    intro i
    simpa [CappedSimplexLP.dualObjective] using hrowEq i
  let imageSet : Set ℝ :=
    ((fun y' : Fin m → Fin n → ℝ ↦
        openingObjective c f x y') ''
      assignmentFeasibleSet x)
  have hImageBdd : BddAbove imageSet := by
    refine ⟨(∑ i, ∑ j, |c i j|) + ∑ j, |f j|, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    exact openingObjective_le_absBound c f hx hy'
  have hLower :
      dualObjective f x u v ≤
        openingValue c f x := by
    calc
      dualObjective f x u v =
          openingObjective c f x y := by
            symm
            exact openingObjective_eq_dualObjective_of_rowEqualities c f hrowObjective
      _ ≤ openingValue c f x := by
            rw [openingValue_eq_sSup]
            exact le_csSup hImageBdd ⟨y, hyFeasible, rfl⟩
  exact le_antisymm
    (openingValue_le_dualObjective c f hx huv.feasible)
    hLower

/-- Changing the opening vector from `x` to `x'` shifts the opening-dual
objective by the affine offset induced by `dualSlope f u`. -/
lemma dualObjective_eq_add_slope
    (f : Fin n → ℝ)
    (x x' : Fin n → ℝ)
    (u : Fin m → Fin n → ℝ)
    (v : Fin m → ℝ) :
    dualObjective f x' u v =
      dualObjective f x u v +
        ∑ j, dualSlope f u j * (x' j - x j) := by
  let g : Fin n → ℝ := dualSlope f u
  have hsplit :
      ∑ j, g j * x' j = ∑ j, g j * x j + ∑ j, g j * (x' j - x j) := by
    -- Split each comparison-point term into the base-point contribution plus the affine offset.
    calc
      ∑ j, g j * x' j = ∑ j, (g j * x j + g j * (x' j - x j)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        ring
      _ = ∑ j, g j * x j + ∑ j, g j * (x' j - x j) := by
        rw [Finset.sum_add_distrib]
  -- Rewrite the dual objective once in terms of the subgradient coordinates and regroup.
  calc
    dualObjective f x' u v =
        (∑ i, v i) + ∑ j, g j * x' j := by
          simp [dualObjective, g,
            dualSlope_apply]
    _ = (∑ i, v i) + (∑ j, g j * x j + ∑ j, g j * (x' j - x j)) := by
          rw [hsplit]
    _ = ((∑ i, v i) + ∑ j, g j * x j) + ∑ j, g j * (x' j - x j) := by
          ring
    _ = dualObjective f x u v +
          ∑ j, dualSlope f u j * (x' j - x j) := by
          simp [dualObjective, g,
            dualSlope_apply]

/-- If `(u,v)` is optimal at the base point `x`, then the comparison
dual objective at `x'` equals `z(x)` plus the same affine subgradient offset. -/
private lemma openingDualObjective_eq_value_add_subgradientOffset_of_optimalDual
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ openingDomain)
    {u : Fin m → Fin n → ℝ}
    {v : Fin m → ℝ}
    (huv : IsDualOptimal c f x u v)
    (x' : Fin n → ℝ) :
    dualObjective f x' u v =
      openingValue c f x +
        ∑ j, dualSlope f u j * (x' j - x j) := by
  -- Transport the affine rewrite through optimal-dual tightness at the base point.
  calc
    dualObjective f x' u v =
        dualObjective f x u v +
          ∑ j, dualSlope f u j * (x' j - x j) :=
      dualObjective_eq_add_slope f x x' u v
    _ = openingValue c f x +
          ∑ j, dualSlope f u j * (x' j - x j) := by
            rw [← openingValue_eq_dualObjective c f hx huv]

/-- Weak duality at a comparison point combined with optimal-dual
tightness at the base point yields the affine supergradient inequality. -/
lemma openingValue_le_add_dualSlope
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ openingDomain)
    {u : Fin m → Fin n → ℝ}
    {v : Fin m → ℝ}
    (huv : IsDualOptimal c f x u v)
    {x' : Fin n → ℝ}
    (hx' : x' ∈ openingDomain) :
    openingValue c f x' ≤
      openingValue c f x +
        ∑ j, dualSlope f u j * (x' j - x j) := by
  -- Compare `z(x')` to the feasible dual objective at `x'`, then rewrite that dual objective
  -- using the optimal-dual certificate at `x`.
  calc
    openingValue c f x' ≤
        dualObjective f x' u v :=
      openingValue_le_dualObjective c f hx' huv.feasible
    _ = openingValue c f x +
          ∑ j, dualSlope f u j * (x' j - x j) :=
      openingDualObjective_eq_value_add_subgradientOffset_of_optimalDual c f hx huv x'

/-- At an opening vector `x ∈ S`, an optimal dual pair yields a supergradient of the opening
value with coordinates `∑_i u_ij - f_j`. -/
theorem dualSlope_is_supergradient
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ openingDomain)
    {u : Fin m → Fin n → ℝ}
    {v : Fin m → ℝ}
    (huv : IsDualOptimal c f x u v) :
    is_supergradient_on
      (openingValue c f)
      openingDomain
      x
      (dualSlope f u) := by
  rw [is_supergradient_on_iff]
  intro x' hx'
  -- The standalone pointwise inequality is exactly the supergradient condition.
  exact openingValue_le_add_dualSlope c f hx huv hx'

/-- The master value is the real supremum of the fixed-opening value `z(x)` over the opening domain. -/
def masterValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) : ℝ :=
  sSup
    ((fun x : Fin n → ℝ ↦
        openingValue c f x) ''
      openingDomain)

/-- Unfolding `masterValue c f` recovers the supremum of
`z(x)` over the set `S`. -/
theorem masterValue_eq_sSup
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    masterValue c f =
      sSup
        ((fun x : Fin n → ℝ ↦
            openingValue c f x) ''
          openingDomain) :=
  rfl

/-- The LP-relaxation value is the real supremum of joint assignment-opening profits over the LP-feasible set. -/
def lpValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) : ℝ :=
  sSup
    ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
        objective c f xy) ''
      lpFeasibleSet)

/-- Unfolding `lpValue c f` recovers the supremum formula for `z_LP`. -/
theorem lpValue_eq_sSup
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    lpValue c f =
      sSup
        ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
            objective c f xy) ''
          lpFeasibleSet) :=
  rfl

/-- With at least one customer and one facility, the supremum of the fixed-opening value over the
opening domain equals the joint LP-relaxation value. -/
theorem masterValue_eq_lpValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (hm : 0 < m)
    (hn : 0 < n) :
    masterValue c f =
      lpValue c f := by
  classical
  let x0 : Fin n → ℝ := fun j ↦ if j = ⟨0, hn⟩ then 1 else 0
  have hx0 : x0 ∈ openingDomain := by
    -- Open a single facility to witness that the master domain is nonempty.
    refine (mem_openingDomain_iff.mpr ?_)
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hj : j = ⟨0, hn⟩
      · simp [x0, hj]
      · simp [x0, hj]
    · have hmem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := by simp
      calc
        1 = x0 ⟨0, hn⟩ := by simp [x0]
        _ ≤ ∑ j, x0 j := by
          exact Finset.single_le_sum
            (fun j _ ↦ by
              by_cases hj : j = ⟨0, hn⟩ <;> simp [x0, hj])
            hmem
  rcases assignmentFeasibleSet_nonempty (m := m) hx0 with ⟨y0, hy0⟩
  have hy0lp : (y0, x0) ∈ lpFeasibleSet := by
    -- Any feasible fiber point over `x0 ∈ S` is LP-feasible after restoring the box bounds on `x0`.
    rcases (mem_openingDomain_iff.mp hx0) with ⟨hxbox0, _⟩
    rcases (mem_assignmentFeasibleSet_iff.mp hy0) with
      ⟨hrow0, hyNonneg0, hyLeX0⟩
    rw [mem_lpFeasibleSet_iff]
    exact ⟨hrow0, hyNonneg0, hyLeX0, fun j ↦ (hxbox0 j).1, fun j ↦ (hxbox0 j).2⟩
  let masterImage : Set ℝ :=
    ((fun x : Fin n → ℝ ↦ openingValue c f x) ''
      openingDomain)
  let lpImage : Set ℝ :=
    ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
        objective c f xy) ''
      lpFeasibleSet)
  have hLpImageNonempty : lpImage.Nonempty := by
    exact ⟨objective c f (y0, x0), ⟨(y0, x0), hy0lp, rfl⟩⟩
  have hLpImageBdd : BddAbove lpImage := by
    refine ⟨(∑ i, ∑ j, |c i j|) + ∑ j, |f j|, ?_⟩
    rintro _ ⟨xy, hxy, rfl⟩
    have hxyDomain : xy.2 ∈ openingDomain :=
      opening_mem_of_mem_lpFeasibleSet hm hxy
    have hxyFiber : xy.1 ∈ assignmentFeasibleSet xy.2 := by
      rcases (mem_lpFeasibleSet_iff.mp hxy) with
        ⟨hrow, hyNonneg, hyLeX, _, _⟩
      exact (mem_assignmentFeasibleSet_iff.mpr
        ⟨hrow, hyNonneg, hyLeX⟩)
    simpa [lpImage] using openingObjective_le_absBound c f hxyDomain hxyFiber
  have hMasterImageNonempty : masterImage.Nonempty := by
    refine ⟨openingValue c f x0, ⟨x0, hx0, rfl⟩⟩
  have hMasterImageBdd : BddAbove masterImage := by
    refine ⟨(∑ i, ∑ j, |c i j|) + ∑ j, |f j|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change openingValue c f x ≤
      (∑ i, ∑ j, |c i j|) + ∑ j, |f j|
    have hFiberNonempty :
        (((fun y : Fin m → Fin n → ℝ ↦ openingObjective c f x y) ''
          assignmentFeasibleSet x)).Nonempty := by
      rcases assignmentFeasibleSet_nonempty (m := m) hx with ⟨y, hy⟩
      exact ⟨openingObjective c f x y, ⟨y, hy, rfl⟩⟩
    -- Bound each fiber supremum by the same global constant.
    rw [openingValue_eq_sSup]
    refine csSup_le hFiberNonempty ?_
    rintro _ ⟨y, hy, rfl⟩
    exact openingObjective_le_absBound c f hx hy
  rw [masterValue_eq_sSup,
    lpValue_eq_sSup]
  refine le_antisymm ?_ ?_
  · refine csSup_le hMasterImageNonempty ?_
    rintro _ ⟨x, hx, rfl⟩
    change openingValue c f x ≤ sSup lpImage
    rw [openingValue_eq_sSup]
    have hFiberNonempty :
        (((fun y : Fin m → Fin n → ℝ ↦ openingObjective c f x y) ''
          assignmentFeasibleSet x)).Nonempty := by
      rcases assignmentFeasibleSet_nonempty (m := m) hx with ⟨y, hy⟩
      exact ⟨openingObjective c f x y, ⟨y, hy, rfl⟩⟩
    refine csSup_le hFiberNonempty ?_
    rintro _ ⟨y, hy, rfl⟩
    -- Each feasible fiber point is already LP-feasible, so its value is bounded by `z_LP`.
    have hxy : (y, x) ∈ lpFeasibleSet := by
      rcases (mem_openingDomain_iff.mp hx) with ⟨hxbox, _⟩
      rcases (mem_assignmentFeasibleSet_iff.mp hy) with
        ⟨hrow, hyNonneg, hyLeX⟩
      rw [mem_lpFeasibleSet_iff]
      exact ⟨hrow, hyNonneg, hyLeX, fun j ↦ (hxbox j).1, fun j ↦ (hxbox j).2⟩
    exact le_csSup hLpImageBdd ⟨(y, x), hxy, rfl⟩
  · refine csSup_le hLpImageNonempty ?_
    rintro _ ⟨xy, hxy, rfl⟩
    have hxyDomain : xy.2 ∈ openingDomain :=
      opening_mem_of_mem_lpFeasibleSet hm hxy
    have hxyFiber : xy.1 ∈ assignmentFeasibleSet xy.2 := by
      rcases (mem_lpFeasibleSet_iff.mp hxy) with
        ⟨hrow, hyNonneg, hyLeX, _, _⟩
      exact (mem_assignmentFeasibleSet_iff.mpr
        ⟨hrow, hyNonneg, hyLeX⟩)
    have hValueLe :
        objective c f xy ≤
          openingValue c f xy.2 := by
      rw [openingValue_eq_sSup]
      have hFiberBdd :
          BddAbove
            (((fun y : Fin m → Fin n → ℝ ↦
                openingObjective c f xy.2 y) ''
              assignmentFeasibleSet xy.2)) := by
        refine ⟨(∑ i, ∑ j, |c i j|) + ∑ j, |f j|, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact openingObjective_le_absBound c f hxyDomain hy
      exact le_csSup hFiberBdd ⟨xy.1, hxyFiber, rfl⟩
    have hMasterLe :
        openingValue c f xy.2 ≤ sSup masterImage := by
      exact le_csSup hMasterImageBdd ⟨xy.2, hxyDomain, rfl⟩
    exact hValueLe.trans hMasterLe

end UncapacitatedFacilityLocation.Relaxation
