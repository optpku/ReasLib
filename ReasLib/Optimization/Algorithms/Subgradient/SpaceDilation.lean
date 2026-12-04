/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Space-dilation subgradient method

The direction is the negative matrix-scaled subgradient `-H g` divided by
`√(gᵀ H g)`. Each iteration also applies a rank-one correction to the
dilation matrix and rescales it. The trajectory starts with a positive scalar
multiple of the identity and uses dimension-dependent constants for the
step size and matrix update. The module also defines the dimension-dependent
rate factor.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

noncomputable section

namespace SpaceDilationMethod

/-- The quadratic denominator `gᵀ H g` used in the normalized direction and matrix update. -/
def denominator
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct g (Matrix.toEuclideanLin H g)

/-- The denominator of the space-dilation update is the quadratic form `gᵀ H g`. -/
theorem denominator_eq
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    denominator H g = dotProduct g (Matrix.toEuclideanLin H g) :=
  rfl

/-- The normalized negative direction `-(√(gᵀ H g))⁻¹ • (H g)`. -/
def direction
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -((Real.sqrt (denominator H g))⁻¹) • Matrix.toEuclideanLin H g

/-- The direction is the negative matrix action on `g` scaled by the inverse square root
of the quadratic denominator. -/
theorem direction_eq
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    direction H g =
      -((Real.sqrt (denominator H g))⁻¹) • Matrix.toEuclideanLin H g :=
  rfl

/-- The rank-one matrix update
`r • (H - (β / (gᵀ H g)) • (H g) (gᵀ H))`. -/
def matrixUpdate
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n))
    (r β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  r •
    (H - (β / denominator H g) •
      Matrix.vecMulVec (H.mulVec g.ofLp) (H.transpose.mulVec g.ofLp))

/-- The matrix update subtracts the outer product of `H g` and `Hᵀ g` scaled by
`β / (gᵀ H g)`, then rescales the result by `r`. -/
theorem matrixUpdate_eq
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (r β : ℝ) :
    matrixUpdate H g r β =
      r •
        (H - (β / denominator H g) •
          Matrix.vecMulVec (H.mulVec g.ofLp) (H.transpose.mulVec g.ofLp)) :=
  rfl

/-- The fixed step size `1 / (n + 1)` in dimension `n`. -/
def stepSize (n : ℕ) : ℝ :=
  1 / (n + 1 : ℝ)

/-- The fixed step size `1 / (n + 1)` is positive in every natural dimension. -/
theorem stepSize_pos (n : ℕ) :
    0 < stepSize n := by
  have hden : 0 < (n + 1 : ℝ) := by
    exact_mod_cast Nat.succ_pos n
  simpa [stepSize] using one_div_pos.mpr hden

/-- The fixed contraction coefficient `2 / (n + 2)` in dimension `n`. -/
def beta (n : ℕ) : ℝ :=
  2 / (n + 2 : ℝ)

/-- The fixed contraction coefficient `2 / (n + 2)` is positive in every natural dimension. -/
theorem beta_pos (n : ℕ) :
    0 < beta n := by
  have hden : 0 < (n + 2 : ℝ) := by
    exact_mod_cast Nat.succ_pos (n + 1)
  simpa [beta] using div_pos (show (0 : ℝ) < 2 by norm_num) hden

/-- If `n ≥ 1`, the fixed contraction coefficient `2 / (n + 2)` is less than one. -/
theorem beta_lt_one {n : ℕ} (hn : 1 ≤ n) :
    beta n < 1 := by
  have hden : (0 : ℝ) < n + 2 := by
    exact_mod_cast Nat.succ_pos (n + 1)
  have hlt : (2 : ℝ) < n + 2 := by
    have hlt_nat : 2 < n + 2 := by
      omega
    exact_mod_cast hlt_nat
  simpa [beta] using (div_lt_one hden).2 hlt

/-- The fixed rescaling factor `n² / (n² - 1)` in dimension `n`. -/
def scaleFactor (n : ℕ) : ℝ :=
  (n : ℝ) ^ (2 : ℕ) / ((n : ℝ) ^ (2 : ℕ) - 1)

/-- If `n ≥ 2`, the fixed rescaling factor `n² / (n² - 1)` is positive. -/
theorem scaleFactor_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < scaleFactor n := by
  have hn' : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have hsq : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hnum : 0 < (n : ℝ) ^ (2 : ℕ) := by
    nlinarith
  have hden : 0 < (n : ℝ) ^ (2 : ℕ) - 1 := by
    nlinarith
  exact div_pos hnum hden

end SpaceDilationMethod

/-- The space-dilation rate factor `(1 - 2 / (n + 1)) ^ (1 / (2 * n)) * n / √(n² - 1)`,
with a real exponent. -/
def spaceDilationRateFactor (n : ℕ) : ℝ :=
  ((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (1 / (2 * n : ℝ)) *
    (n : ℝ) / Real.sqrt ((n : ℝ) ^ (2 : ℕ) - 1)

/-- A space-dilation subgradient run for `f : ℝ^n → ℝ` in dimension `n ≥ 2`.
The run starts from `x₁` and `H₁ = α I` with `α > 0`. For each stage `k ≥ 1`,
the chosen vector `g_k` belongs to the vector subdifferential of `f` at `x_k`, and
`g_kᵀ H_k g_k > 0`. The fixed step size, rescaling factor, and contraction coefficient are
`α_k = 1 / (n + 1)`, `r_k = n² / (n² - 1)`, and `β_k = 2 / (n + 2)`.
The updates are `x_(k + 1) = x_k - α_k • (√(g_kᵀ H_k g_k))⁻¹ • (H_k g_k)` and
`H_(k + 1) = r_k • (H_k - (β_k / (g_kᵀ H_k g_k)) • (H_k g_k) (g_kᵀ H_k))`. -/
structure SpaceDilationMethod (n : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  initialPoint : EuclideanSpace ℝ (Fin n)
  initialScale : ℝ
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  subgradient : ℕ → EuclideanSpace ℝ (Fin n)
  dilation : ℕ → Matrix (Fin n) (Fin n) ℝ
  dimension_two_le : 2 ≤ n
  initialScale_pos : 0 < initialScale
  iterate_one : iterate 1 = initialPoint
  dilation_one : dilation 1 = initialScale • (1 : Matrix (Fin n) (Fin n) ℝ)
  subgradient_mem {k : ℕ} (hk : 1 ≤ k) :
    subgradient k ∈ innerProductSubdifferentialAt objective (iterate k)
  denominator_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < SpaceDilationMethod.denominator (dilation k) (subgradient k)
  iterate_succ {k : ℕ} (hk : 1 ≤ k) :
    iterate (k + 1) =
      iterate k + SpaceDilationMethod.stepSize n • SpaceDilationMethod.direction (dilation k) (subgradient k)
  dilation_succ {k : ℕ} (hk : 1 ≤ k) :
    dilation (k + 1) =
      SpaceDilationMethod.matrixUpdate
        (dilation k)
        (subgradient k)
        (SpaceDilationMethod.scaleFactor n)
        (SpaceDilationMethod.beta n)

namespace SpaceDilationMethod

variable {n : ℕ}

/-- The objective value `f(x_k)` attached to the stage-`k` iterate. -/
def objectiveValueAt
    (method : SpaceDilationMethod n) (k : ℕ) : ℝ :=
  method.objective (method.iterate k)

/-- The objective value at stage `k` is the objective evaluated at the stored iterate. -/
@[simp] theorem objectiveValueAt_eq
    (method : SpaceDilationMethod n) (k : ℕ) :
    method.objectiveValueAt k = method.objective (method.iterate k) :=
  rfl

/-- The quadratic denominator `g_kᵀ H_k g_k` at stage `k`. -/
def denominatorAt
    (method : SpaceDilationMethod n) (k : ℕ) : ℝ :=
  denominator (method.dilation k) (method.subgradient k)

/-- The normalized negative direction computed from `H_k` and `g_k`. -/
def directionAt
    (method : SpaceDilationMethod n) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  direction (method.dilation k) (method.subgradient k)

/-- The rank-one matrix update computed from `H_k` and `g_k` with the fixed coefficients. -/
def matrixUpdateAt
    (method : SpaceDilationMethod n) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  matrixUpdate
    (method.dilation k)
    (method.subgradient k)
    (scaleFactor n)
    (beta n)

/-- The stage-`k` denominator is the quadratic form evaluated on `H_k` and `g_k`. -/
theorem denominatorAt_eq
    (method : SpaceDilationMethod n) (k : ℕ) :
    method.denominatorAt k =
      denominator (method.dilation k) (method.subgradient k) :=
  rfl

/-- The stage-`k` direction is the normalized negative direction evaluated on `H_k` and `g_k`. -/
theorem directionAt_eq
    (method : SpaceDilationMethod n) (k : ℕ) :
    method.directionAt k =
      direction (method.dilation k) (method.subgradient k) :=
  rfl

/-- The stage-`k` matrix update is the rank-one correction evaluated on `H_k` and `g_k`
with rescaling factor `n² / (n² - 1)` and contraction coefficient `2 / (n + 2)`. -/
theorem matrixUpdateAt_eq
    (method : SpaceDilationMethod n) (k : ℕ) :
    method.matrixUpdateAt k =
      matrixUpdate
        (method.dilation k)
        (method.subgradient k)
        (scaleFactor n)
        (beta n) :=
  rfl

/-- For every `k ≥ 1`, the chosen vector `g_k` lies in the vector subdifferential of the objective
at `x_k`. -/
theorem subgradient_mem_at
    (method : SpaceDilationMethod n) {k : ℕ} (hk : 1 ≤ k) :
    method.subgradient k ∈ innerProductSubdifferentialAt method.objective (method.iterate k) :=
  method.subgradient_mem hk

/-- The dimension of a space-dilation run is strictly greater than one. -/
theorem one_lt_dimension
    (method : SpaceDilationMethod n) :
    1 < n := by
  exact lt_of_lt_of_le (by decide : 1 < 2) method.dimension_two_le

/-- For `k ≥ 1`, the stage denominator `g_kᵀ H_k g_k` is positive. -/
theorem denominator_pos_at
    (method : SpaceDilationMethod n) {k : ℕ} (hk : 1 ≤ k) :
    0 < method.denominatorAt k := by
  simpa [denominatorAt] using method.denominator_pos hk

/-- For `k ≥ 1`, the next iterate adds the stage direction scaled by `1 / (n + 1)`. -/
theorem iterate_succ_eq_add_direction
    (method : SpaceDilationMethod n) {k : ℕ} (hk : 1 ≤ k) :
    method.iterate (k + 1) = method.iterate k + stepSize n • method.directionAt k := by
  simpa [directionAt] using method.iterate_succ hk

/-- For `k ≥ 1`, the next dilation matrix is the stage update computed from `H_k`, `g_k`,
and the fixed rescaling and contraction coefficients. -/
theorem dilation_succ_eq_matrixUpdateAt
    (method : SpaceDilationMethod n) {k : ℕ} (hk : 1 ≤ k) :
    method.dilation (k + 1) = method.matrixUpdateAt k := by
  simpa [matrixUpdateAt] using method.dilation_succ hk

end SpaceDilationMethod
