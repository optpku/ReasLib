/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ContDiff.Lipschitz
public import ReasLib.Analysis.Convex.UniformConvexity

/-!
# Higher-order condition numbers

The degree-`p` condition number is the supremum of admissible
degree-`p` uniform-convexity coefficients divided by the optimal
Lipschitz constant for the `(p - 1)`st derivative, when the parameters
are finite and the denominator is positive. The module also defines
classes combining degree-two and degree-three uniform convexity with
global derivative Lipschitz bounds, and proves positivity of the
uniform-convexity parameters supplied by these classes.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Section 4.2.
-/

public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The degree-`p` condition number `γ_p(f)` is the ratio `σ_p(f) / L_p(f)` of the
degree-`p` uniform-convexity supremum and the degree-`p` Lipschitz infimum for the
`(p - 1)`st derivative. It assumes a nonempty, bounded-above set of positive
uniform-convexity coefficients, a finite Lipschitz witness, and a strictly positive infimum. -/
@[expose] noncomputable def conditionNumberOfDegree
    (f : E → ℝ) (p : ℕ)
    [HasUniformConvexityParameterOfDegree p f]
    [HasIteratedFDerivLipschitzConstantOfDegree p f]
    [HasPositiveIteratedFDerivLipschitzConstantOfDegree p f] : ℝ :=
  uniformConvexityParameterOfDegree f p / iteratedFDerivLipschitzConstantOfDegree f p


namespace DegreeConditioning

scoped notation:max "L[" p "](" f ")" => iteratedFDerivLipschitzConstantOfDegree f p
scoped notation:max "σ[" p "](" f ")" => uniformConvexityParameterOfDegree f p
scoped notation:max "γ[" p "](" f ")" => conditionNumberOfDegree f p

end DegreeConditioning

open scoped DegreeConditioning

/-- Expanding `γ[p](f)` recovers the quotient `σ[p](f) / L[p](f)`. -/
theorem conditionNumberOfDegree_eq_ratio
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (p : ℕ)
    [HasUniformConvexityParameterOfDegree p f]
    [HasIteratedFDerivLipschitzConstantOfDegree p f]
    [HasPositiveIteratedFDerivLipschitzConstantOfDegree p f] :
    γ[p](f) = σ[p](f) / L[p](f) :=
  rfl

/-- A real-valued objective has finite positive uniform-convexity parameters at degrees two
and three and a finite global Lipschitz bound for the second Taylor coefficient. Each
uniform-convexity certificate supplies a positive global power-modulus coefficient and
boundedness above of the set of such coefficients. -/
class IsInFunctionClassF23 (f : E → ℝ) : Prop where
  /-- The degree-two uniform-convexity parameter of `f` is a genuine finite real parameter. -/
  degreeTwo_uniform : HasUniformConvexityParameterOfDegree 2 f
  /-- The degree-three uniform-convexity parameter of `f` is a genuine finite real parameter. -/
  degreeThree_uniform : HasUniformConvexityParameterOfDegree 3 f
  /-- The degree-three Lipschitz constant of `f` is finite. -/
  degreeThree_lipschitz : HasIteratedFDerivLipschitzConstantOfDegree 3 f

attribute [instance] IsInFunctionClassF23.degreeTwo_uniform
attribute [instance] IsInFunctionClassF23.degreeThree_uniform
attribute [instance] IsInFunctionClassF23.degreeThree_lipschitz

namespace IsInFunctionClassF23

/-- For an objective in the class, both canonical uniform-convexity parameters,
at degrees two and three, are strictly positive. -/
theorem sigma_pos {f : E → ℝ} (hf : IsInFunctionClassF23 f) :
    0 < @uniformConvexityParameterOfDegree E _ _ f 2 hf.degreeTwo_uniform ∧
    0 < @uniformConvexityParameterOfDegree E _ _ f 3 hf.degreeThree_uniform :=
  ⟨HasUniformConvexityParameterOfDegree.uniformConvexityParameterOfDegree_pos
      (hf := hf.degreeTwo_uniform),
    HasUniformConvexityParameterOfDegree.uniformConvexityParameterOfDegree_pos
      (hf := hf.degreeThree_uniform)⟩

end IsInFunctionClassF23

/-- A real-valued objective in `𝓕₂Lip` has a finite positive degree-two uniform-convexity
parameter and finite global Lipschitz bounds for its first and second Taylor coefficients.
The uniform-convexity certificate supplies a positive global power-modulus coefficient and
boundedness above of the set of admissible positive coefficients. -/
class IsInFunctionClassF2Lip (f : E → ℝ) : Prop where
  /-- The degree-two uniform-convexity parameter of `f` is a genuine finite real parameter. -/
  degreeTwo_uniform : HasUniformConvexityParameterOfDegree 2 f
  /-- The gradient of `f` admits a global Lipschitz constant. -/
  degreeTwo_lipschitz : HasIteratedFDerivLipschitzConstantOfDegree 2 f
  /-- The Hessian of `f` admits a global Lipschitz constant. -/
  degreeThree_lipschitz : HasIteratedFDerivLipschitzConstantOfDegree 3 f

attribute [instance] IsInFunctionClassF2Lip.degreeTwo_uniform
attribute [instance] IsInFunctionClassF2Lip.degreeTwo_lipschitz
attribute [instance] IsInFunctionClassF2Lip.degreeThree_lipschitz

namespace IsInFunctionClassF2Lip

/-- The degree-two uniform-convexity parameter of an objective in `𝓕₂Lip` is positive. -/
theorem sigma_pos {f : E → ℝ} (hf : IsInFunctionClassF2Lip f) :
    0 < @uniformConvexityParameterOfDegree E _ _ f 2 hf.degreeTwo_uniform :=
  HasUniformConvexityParameterOfDegree.uniformConvexityParameterOfDegree_pos
    (hf := hf.degreeTwo_uniform)

end IsInFunctionClassF2Lip
