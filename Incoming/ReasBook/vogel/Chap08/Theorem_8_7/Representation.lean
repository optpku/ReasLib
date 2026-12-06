/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.LocalInverseRepresentation
public import ReasLib.Analysis.Convex.Conjugate.Optimizer
public import ReasLib.Analysis.InnerProductSpace.Asymptotics

/-!
# Local representations in conjugate differentiation

The inner-product displacement estimate controls a first-order remainder.
Local inverse representations and continuous admissible maximizers give
gradient formulas for conjugate representatives.
-/

public section

open Filter
open scoped Topology

/- Continuity makes the inner-product cross term negligible to first order. -/
#check (_root_.isLittleO_inner_sub_of_continuousAt :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E) (y : E),
    ContinuousAt G y →
    (fun z ↦ inner ℝ (G z - G y) (z - y)) =o[𝓝 y] (fun z ↦ z - y))

/- The representative has gradient G y at y when G is continuous there,
its displacement is locally O(z - y), and H (G y) = y identifies the
gradient of φ at G y. -/
#check (_root_.hasGradientAt_inner_sub_comp_of_inversePoint :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : E → ℝ) (G H : E → E) (y : E),
    HasGradientAt φ (H (G y)) (G y) →
    ContinuousAt G y →
    ((fun z ↦ G z - G y) =O[𝓝 y] (fun z ↦ z - y)) →
    H (G y) = y →
    HasGradientAt (fun z ↦ inner ℝ (G z) z - φ (G z)) (G y) y)

/- A function locally represented by the inverse-branch expression
has gradient G y near y₀ under local big-O control of the branch displacement. -/
#check (_root_.eventually_hasGradientAt_of_localInverseRepresentation :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ φStar : E → ℝ) (G H : E → E) (x₀ y₀ : E),
    (∀ᶠ x in 𝓝 x₀, HasGradientAt φ (H x) x) →
    Tendsto G (𝓝 y₀) (𝓝 x₀) →
    (∀ᶠ y in 𝓝 y₀, ContinuousAt G y) →
    (∀ᶠ y in 𝓝 y₀, (fun z ↦ G z - G y) =O[𝓝 y] (fun z ↦ z - y)) →
    (∀ᶠ y in 𝓝 y₀, H (G y) = y) →
    (∀ᶠ y in 𝓝 y₀, φStar y = inner ℝ (G y) y - φ (G y)) →
    ∀ᶠ y in 𝓝 y₀, HasGradientAt φStar (G y) y)

/- vogel | Chap08.Theorem_8_7 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_7.Representation
A continuous choice of admissible maximizers differentiates the conjugate functional. -/
#check (_root_.ConvexAnalysis.hasGradientAt_conjugateFunctionalToReal_of_continuousOptimizer :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : Set E) (φ : E → ℝ) (G : E → E) (y : E),
    ContinuousAt G y →
    (∀ᶠ z in 𝓝 y, G z ∈ C) →
    (∀ᶠ z in 𝓝 y,
      ConvexAnalysis.conjugateFunctional C φ z = ((inner ℝ (G z) z - φ (G z) : ℝ) : EReal)) →
    HasGradientAt (fun z ↦ (ConvexAnalysis.conjugateFunctional C φ z).toReal) (G y) y)

namespace VariationalRegularization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The real part of the conjugate restricted to `C` has gradient `G y` at `y`
when `G` is continuous at `y` and selects admissible maximizers near `y`. -/
theorem hasGradientAt_conjugateFunctionalToReal_of_continuous_optimizer
    (C : Set E) (φ : E → ℝ) (G : E → E) (y : E)
    (hG : ContinuousAt G y)
    (hmem : ∀ᶠ z in 𝓝 y, G z ∈ C)
    (hrepr : ∀ᶠ z in 𝓝 y,
      ConvexAnalysis.conjugateFunctional C φ z = ((inner ℝ (G z) z - φ (G z) : ℝ) : EReal)) :
    HasGradientAt (fun z ↦ (ConvexAnalysis.conjugateFunctional C φ z).toReal) (G y) y :=
  ConvexAnalysis.hasGradientAt_conjugateFunctionalToReal_of_continuousOptimizer
    C φ G y hG hmem hrepr

end VariationalRegularization
