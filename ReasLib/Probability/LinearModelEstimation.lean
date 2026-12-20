/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Notation
public import ReasLib.Probability.LinearEstimation

/-!
# Best linear unbiased estimation for a linear model

The objective is the expected squared Euclidean error. For a design matrix, an
admissible estimator uses a left-inverse coefficient matrix, has expectation
equal to the target, and has finite second moment.
-/

public section

noncomputable section

open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n]

/-- The BLUE objective `J(Xhat) = μ[fun ω ↦ ‖Xhat ω - x‖ ^ 2]`. -/
@[expose]
def blueObjective (μ : MeasureTheory.Measure Ω) (x : EuclideanSpace ℝ n)
    (Xhat : Ω → EuclideanSpace ℝ n) : ℝ :=
  μ[fun ω ↦ ‖Xhat ω - x‖ ^ 2]

/-- The defining formula for `blueObjective`. -/
theorem blueObjective_def (μ : MeasureTheory.Measure Ω) (x : EuclideanSpace ℝ n)
    (Xhat : Ω → EuclideanSpace ℝ n) :
    blueObjective μ x Xhat = μ[fun ω ↦ ‖Xhat ω - x‖ ^ 2] := by
  -- Unfold the objective to expose the defining expectation formula.
  simp [blueObjective]

namespace LinearModel

section

variable [DecidableEq n]
variable {m : Type w} [Fintype m] [DecidableEq m]

/-- A linear estimator of `Z` is admissible for the design matrix `K` if its coefficient
matrix `B` is a left inverse of `K` (`B * K = 1`), its expectation is `x`, and it has
finite second moment. -/
@[expose]
def blueAdmissibleSet (K : Matrix m n ℝ) (μ : MeasureTheory.Measure Ω)
    (x : EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) : Set (Ω → EuclideanSpace ℝ n) :=
  { Xhat | (∃ B : Matrix n m ℝ, Xhat = linearEstimator B Z ∧ B * K = 1) ∧
      μ[Xhat] = x ∧
      MeasureTheory.MemLp Xhat 2 μ }

/-- Membership in `blueAdmissibleSet K μ x Z` requires a linear estimator of `Z` whose
coefficient matrix is a left inverse of `K`. The estimator must also have expectation `x`
and finite second moment. -/
theorem mem_blueAdmissibleSet_iff (K : Matrix m n ℝ) (μ : MeasureTheory.Measure Ω)
    (x : EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n) :
    Xhat ∈ blueAdmissibleSet K μ x Z ↔
      (∃ B : Matrix n m ℝ, Xhat = linearEstimator B Z ∧ B * K = 1) ∧
        μ[Xhat] = x ∧
        MeasureTheory.MemLp Xhat 2 μ := by
  -- Membership is definitionally the conjunction of the three admissibility conditions.
  rfl

/-- A candidate estimator is BLUE when it is admissible and minimizes `blueObjective` on the
admissible class. -/
structure IsBestLinearUnbiasedEstimator
    (K : Matrix m n ℝ) (μ : MeasureTheory.Measure Ω) (x : EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n) : Prop where
  /-- The estimator belongs to the admissible BLUE class. -/
  mem_admissible : Xhat ∈ blueAdmissibleSet K μ x Z
  /-- The estimator minimizes the mean squared error on the admissible BLUE class. -/
  optimal : IsMinOn (blueObjective μ x) (blueAdmissibleSet K μ x Z) Xhat

/-- `IsBestLinearUnbiasedEstimator K μ x Z Xhat` means that `Xhat` is admissible and minimizes
`blueObjective μ x` on `blueAdmissibleSet K μ x Z`. -/
theorem isBestLinearUnbiasedEstimator_iff
    (K : Matrix m n ℝ) (μ : MeasureTheory.Measure Ω) (x : EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m)
    (Xhat : Ω → EuclideanSpace ℝ n) :
    IsBestLinearUnbiasedEstimator K μ x Z Xhat ↔
      Xhat ∈ blueAdmissibleSet K μ x Z ∧
      IsMinOn (blueObjective μ x) (blueAdmissibleSet K μ x Z) Xhat :=
  by
    constructor
    · intro h
      exact ⟨h.mem_admissible, h.optimal⟩
    · rintro ⟨h_mem, h_opt⟩
      exact ⟨h_mem, h_opt⟩

namespace IsBestLinearUnbiasedEstimator

set_option linter.defProp false in
/-- Construct a BLUE certificate from admissibility and optimality data. -/
def ofMemOptimal (K : Matrix m n ℝ) (μ : MeasureTheory.Measure Ω) (x : EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n)
    (h_mem : Xhat ∈ blueAdmissibleSet K μ x Z)
    (h_opt : IsMinOn (blueObjective μ x) (blueAdmissibleSet K μ x Z) Xhat) :
    IsBestLinearUnbiasedEstimator K μ x Z Xhat :=
  { mem_admissible := h_mem
    optimal := h_opt }

end IsBestLinearUnbiasedEstimator

end

end LinearModel

end ProbabilityTheory
