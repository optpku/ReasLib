/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.PrimalSpace
public import ReasLib.Analysis.Calculus.Gradient.PowerDistance

/-!
# Power distance in the primal norm

A bilinear form with positive-definite quadratic map induces a norm on its
primal space. The centered power function evaluates to `(1 / p) * ‖x - x₀‖ ^ p`
in that norm, using real powers.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 4, Section 4.2.
-/

public section

noncomputable section

universe u

open LinearMap (BilinForm)

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- For a bilinear form `B` with positive-definite quadratic map, the degree-`p` power function
centered at `x₀` is the power distance in the primal norm on `PrimalSpace B`. -/
@[expose] def powerFunction (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef] (p : ℝ)
    (x0 : BilinForm.PrimalSpace B) : BilinForm.PrimalSpace B → ℝ :=
  powerDistance (E := BilinForm.PrimalSpace B) p x0

/-- Evaluating the centered power function at `x` gives `(1 / p) * ‖x - x₀‖^p`, with the norm
on `PrimalSpace B` induced by the positive-definite quadratic map of `B`. -/
theorem powerFunction_apply (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef] (p : ℝ)
    (x0 x : BilinForm.PrimalSpace B) :
    powerFunction B p x0 x = (1 / p) * Real.rpow ‖x - x0‖ p :=
  powerDistance_apply (E := BilinForm.PrimalSpace B) p x0 x
