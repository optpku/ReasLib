import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.Optimization.QuadraticProximal
import ReasLib.Optimization.Proximal.Quadratic

open Matrix
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- Proposition 6.2.3: the shifted-inverse center. -/
#check (quadratic_prox_center :
  Matrix ι ι ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/- Proposition 6.2.3: the real quadratic penalized value. -/
#check (quadratic_penalized_value :
  Matrix ι ι ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)

/- Proposition 6.2.3: the quadratic remainder. -/
#check (quadratic_prox_error : Matrix ι ι ℝ → EuclideanSpace ℝ ι → ℝ)

/- Proposition 6.2.3: the shifted-inverse center solves the normal equation. -/
#check (shifted_inverse_solves_quadratic_normal_equation :
  ∀ (A : Matrix ι ι ℝ), A.PosSemidef → ∀ (b x : EuclideanSpace ℝ ι),
    (A + 1).toEuclideanLin (quadratic_prox_center A b x) = x - b)

/- Proposition 6.2.3: completion of the square at the shifted-inverse center. -/
#check (quadratic_penalized_value_center_add_error :
  ∀ (A : Matrix ι ι ℝ), A.PosSemidef → ∀ (b x z : EuclideanSpace ℝ ι),
    quadratic_penalized_value A b x (quadratic_prox_center A b x + z) =
      quadratic_penalized_value A b x (quadratic_prox_center A b x) + quadratic_prox_error A z)

/- Proposition 6.2.3: nonnegativity of the quadratic remainder. -/
#check (quadratic_prox_error_nonneg :
  ∀ (A : Matrix ι ι ℝ), A.PosSemidef → ∀ (z : EuclideanSpace ℝ ι),
    0 ≤ quadratic_prox_error A z)

/- Proposition 6.2.3: the proximal mapping of the Euclidean quadratic-affine function
is the singleton obtained by applying the shifted inverse to `x - b`. -/
#check (prox_quadratic_affine_function_eq_singleton :
  ∀ (A : Matrix ι ι ℝ), A.PosSemidef → ∀ (b x : EuclideanSpace ℝ ι),
    prox[fun y : EuclideanSpace ℝ ι ↦
      (((1 / 2 : ℝ) * ⟪A.toEuclideanLin y, y⟫ + ⟪b, y⟫ : ℝ) : EReal)] x =
      {((A + 1)⁻¹).toEuclideanLin (x - b)})
