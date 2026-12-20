/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.FeasibleRegion

/-!
# The mixing set and make-or-buy costs

A mixing-set point consists of a nonnegative continuous production amount
`y` and nonnegative integer purchases `x i`. Each demand `b i` is covered
by `y + x i`. The module expresses these conditions as a mixed-integer
linear feasible set.

The make-or-buy objective adds production cost to the weighted purchase
cost. The module gives its coordinate formula and the set of values
attained on feasible points.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 2.9.
-/

open scoped IntegerVectorNotation

@[expose] public section

namespace Mixing

variable {n : ℕ}

/-- The tuple embedding sending a purchase vector and production amount to a mixed point with one continuous coordinate. -/
def point (x : Fin n → ℝ) (y : ℝ) : MixedRealPoint n 1 := (x, fun _ ↦ y)

/-- The first projection of `point x y` is the purchase vector `x`. -/
theorem point_fst {x : Fin n → ℝ} {y : ℝ} : (point x y).1 = x := by rfl

/-- Every coordinate of the continuous block of `point x y` equals `y`. -/
theorem point_snd {x : Fin n → ℝ} {y : ℝ} (j : Fin 1) : (point x y).2 j = y := by
  fin_cases j
  rfl

/-- The mixing set for demand vector `b` given by the corresponding mixed-integer feasible region. -/
def feasibleSet (b : Fin n → ℝ) : Set (MixedRealPoint n 1) :=
  milp_feasible_set (Matrix.of fun i j ↦ if j = i then (-1 : ℝ) else 0)
    (Matrix.of fun _ _ ↦ (-1 : ℝ)) (fun i ↦ -b i)

end Mixing

namespace MixingNotation
scoped notation:max "MIX[" b "]" => Mixing.feasibleSet b
end MixingNotation

namespace Mixing
open scoped MixingNotation

/-- Membership in `MIX[b]` is equivalent to nonnegativity, purchase integrality, and covering inequalities. -/
theorem mem_feasibleSet_iff {b : Fin n → ℝ} {xy : MixedRealPoint n 1} :
    xy ∈ MIX[b] ↔ 0 ≤ xy.2 0 ∧ 0 ≤ xy.1 ∧ xy.1 ∈ ℤ^n ∧
      ∀ i : Fin n, b i ≤ xy.2 0 + xy.1 i := by
  rw [feasibleSet, mem_milp_feasible_set_iff_mem_mixed_integer_lattice]
  have hrow (i : Fin n) :
      (Matrix.mulVec (Matrix.of fun (k j : Fin n) ↦ if j = k then (-1 : ℝ) else 0) xy.1) i +
        (Matrix.mulVec (Matrix.of fun (_ : Fin n) (_ : Fin 1) ↦ (-1 : ℝ)) xy.2) i ≤ -b i ↔
        b i ≤ xy.2 0 + xy.1 i := by
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply, ite_mul,
      neg_one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.sum_univ_one]
    rw [← neg_add, neg_le_neg_iff, add_comm (xy.1 i) (xy.2 0)]
  constructor
  · rintro ⟨hineq, hx_nonneg, hy_nonneg, hxy_lattice⟩
    have hx_integral : xy.1 ∈ ℤ^n := by
      exact mem_integerVectors_iff.mpr <| mem_mixed_integer_lattice_exists_iff.mp hxy_lattice
    refine ⟨hy_nonneg 0, hx_nonneg, hx_integral, ?_⟩
    intro i
    exact (hrow i).mp (hineq i)
  · rintro ⟨hy_nonneg, hx_nonneg, hx_integral, hcover⟩
    refine ⟨?_, hx_nonneg, ?_, ?_⟩
    · intro i
      exact (hrow i).mpr (hcover i)
    · intro j
      fin_cases j
      simpa using hy_nonneg
    · exact mem_mixed_integer_lattice_exists_iff.mpr <| mem_integerVectors_iff.mp hx_integral

/-- `MIX[b]` is definitionally the displayed specialization of `milp_feasible_set`. -/
theorem feasibleSet_eq_milp_feasible_set (b : Fin n → ℝ) :
    MIX[b] = milp_feasible_set (Matrix.of fun i j ↦ if j = i then (-1 : ℝ) else 0)
      (Matrix.of fun _ _ ↦ (-1 : ℝ)) (fun i ↦ -b i) := rfl

/-- Membership of `point x y` in `MIX[b]` is equivalent to the source-coordinate conditions. -/
theorem point_mem_feasibleSet_iff {b : Fin n → ℝ} {x : Fin n → ℝ} {y : ℝ} :
    point x y ∈ MIX[b] ↔ 0 ≤ y ∧ 0 ≤ x ∧ x ∈ ℤ^n ∧
      ∀ i : Fin n, b i ≤ y + x i := by
  simpa [point_fst, point_snd] using
    (mem_feasibleSet_iff : point x y ∈ MIX[b] ↔ 0 ≤ (point x y).2 0 ∧
      0 ≤ (point x y).1 ∧ (point x y).1 ∈ ℤ^n ∧
      ∀ i : Fin n, b i ≤ (point x y).2 0 + (point x y).1 i)

end Mixing

namespace Mixing

open scoped BigOperators MixingNotation

variable {n : ℕ}

/-- The expected-cost objective on a mixing-set point, with purchase coefficients `c * p` and production coefficient `h`. -/
@[expose] def makeOrBuyObjective
    (h c : ℝ) (p : Fin n → ℝ) : MixedRealPoint n 1 → ℝ :=
  mixed_linear_objective (fun i ↦ c * p i) (fun _ ↦ h)

/-- The make-or-buy objective is the corresponding mixed linear objective. -/
theorem makeOrBuyObjective_eq_mixed_linear_objective
    (h c : ℝ) (p : Fin n → ℝ) :
    makeOrBuyObjective h c p =
      mixed_linear_objective (fun i ↦ c * p i) (fun _ ↦ h) :=
  rfl

/-- Coordinate expansion of the make-or-buy expected-cost objective. -/
theorem makeOrBuyObjective_def
    (h c : ℝ) (p : Fin n → ℝ) (xy : MixedRealPoint n 1) :
    makeOrBuyObjective h c p xy = h * xy.2 0 + c * ∑ i, p i * xy.1 i := by
  rw [makeOrBuyObjective_eq_mixed_linear_objective, mixed_linear_objective_def]
  simp_rw [dotProduct, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp [add_comm]

/-- The set of attainable make-or-buy objective values on the mixing set `MIX[b]`. -/
@[expose] def makeOrBuyObjectiveValues
    (h c : ℝ) (b p : Fin n → ℝ) : Set ℝ :=
  makeOrBuyObjective h c p '' MIX[b]

/-- Membership in the attainable objective-value set is witnessed by a feasible point. -/
theorem mem_makeOrBuyObjectiveValues_iff
    {h c : ℝ} {b p : Fin n → ℝ} {r : ℝ} :
    r ∈ makeOrBuyObjectiveValues h c b p ↔
      ∃ xy : MixedRealPoint n 1, xy ∈ MIX[b] ∧ makeOrBuyObjective h c p xy = r :=
  Iff.rfl

/-- Every feasible mixing-set point contributes its objective value to the attainable set. -/
theorem makeOrBuyObjective_mem_values
    {h c : ℝ} {b p : Fin n → ℝ} {xy : MixedRealPoint n 1}
    (hxy : xy ∈ MIX[b]) :
    makeOrBuyObjective h c p xy ∈ makeOrBuyObjectiveValues h c b p :=
  ⟨xy, hxy, rfl⟩

/-- The displayed scalar make-or-buy cost of a feasible point is attainable. -/
theorem explicitCost_mem_makeOrBuyObjectiveValues
    {h c : ℝ} {b p : Fin n → ℝ} {xy : MixedRealPoint n 1}
    (hxy : xy ∈ MIX[b]) :
    h * xy.2 0 + c * ∑ i, p i * xy.1 i ∈ makeOrBuyObjectiveValues h c b p := by
  rw [← makeOrBuyObjective_def]
  exact makeOrBuyObjective_mem_values hxy

end Mixing

end
