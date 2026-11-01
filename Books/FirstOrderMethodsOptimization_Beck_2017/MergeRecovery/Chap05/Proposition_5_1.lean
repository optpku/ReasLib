import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_34
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_45
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_4
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1
import ReasLib.MergeRecovery.PrivateAccess

open Matrix
open WithLp (ofLp toLp)
open scoped RealInnerProductSpace
open scoped Matrix

universe u

noncomputable section

section

variable {ι : Type u} [Fintype ι]

local notation "E" => ι → ℝ

/- Proposition 5.1 is `source-facing`: it studies the quadratic-affine function from
Chapter 4 under the Chapter 5 owner predicate `is_l_smooth_on`, after transporting a finite real
product `ι → ℝ`, and hence `ℝ^n` when `ι = Fin n`, to the canonical `WithLp p` model. Domain
sampling points to the owner abstractions `quadratic_affine_function`, `is_l_smooth_on`, and the
induced matrix norm `‖A‖[p,q]` from Chapter 1. -/

/- The quadratic-affine function `x ↦ (1 / 2) xᵀ A x + bᵀ x + c`, viewed on the canonical
`WithLp p` model of a finite real product, specializing to `ℝ^n` for `ι = Fin n`. -/
section

variable [DecidableEq ι]

local notation "X" => EuclideanSpace ℝ ι

-- Proof sketch: identify the `p = 2` coordinate model with `EuclideanSpace ℝ ι`; the quadratic
-- term becomes the Euclidean pairing against `A.toEuclideanLin`, and the linear term becomes the
-- standard inner product with `b`.
/- The Chapter 5 coordinate quadratic owner at `p = 2` is the intrinsic Euclidean quadratic
`x ↦ (1 / 2) ⟪A.toEuclideanLin x, x⟫ + ⟪b, x⟫`. -/
end

section

-- Proof sketch: the quadratic derivative is organized through the bounded bilinear owner
-- `dotProduct`; turning it into a continuous bilinear map lets the main proof use the standard
-- `hasFDerivAt_of_bilinear` calculus route instead of repeated coordinate expansions.
/- Helper for Proposition 5.1: the coordinate dot product, packaged as a continuous bilinear map
on `ι → ℝ`. -/
private abbrev source0_dotProductContinuousBilin : E →L[ℝ] E →L[ℝ] ℝ :=
  ((((↑(LinearMap.toContinuousLinearMap : ((E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ))) :
      ((E →ₗ[ℝ] ℝ) →ₗ[ℝ] E →L[ℝ] ℝ)) ∘ₗ dotProductBilin ℝ ℝ).toContinuousLinearMap)

-- Proof sketch: first differentiate the coordinate quadratic on `ι → ℝ`; bilinearity gives the
-- two raw derivative terms, and symmetry of `A` collapses them to the single functional against
-- `A *ᵥ x + b`.
/- Helper for Proposition 5.1: the Fréchet derivative of the coordinate quadratic-affine map is
the dot-product functional with coefficient `A *ᵥ x + b`. -/
end

end
