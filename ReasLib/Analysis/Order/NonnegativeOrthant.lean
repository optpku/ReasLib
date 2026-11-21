module

public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.PolarCone
public import ReasLib.Analysis.Convex.SupportFunction
import Mathlib.Geometry.Manifold.Instances.Real

/-! The nonnegative orthant in finite-dimensional real coordinate space. -/

/-- A vector belongs to the nonnegative orthant exactly when each of its coordinates is nonnegative. -/
public theorem mem_nonnegativeOrthant_iff (n : ℕ) {x : Fin n → ℝ} :
    x ∈ Set.Ici (0 : Fin n → ℝ) ↔ ∀ i, 0 ≤ x i := by
  simp [Pi.le_def]

namespace NonnegativeOrthant

/-- The polar cone of the nonnegative orthant is the Euclidean-dual image of the
nonpositive orthant. -/
public theorem polar_cone_nonnegative_orthant_eq_image_nonpositive_orthant (n : ℕ) :
    polar_cone (Set.Ici (0 : Fin n → ℝ)) =
      dotProductEquiv ℝ (Fin n) '' Set.Iic (0 : Fin n → ℝ) := by
  ext y
  constructor
  · intro hy
    refine ⟨(dotProductEquiv ℝ (Fin n)).symm y, ?_, by simp⟩
    intro i
    have hyi : y (Pi.single i (1 : ℝ)) ≤ 0 :=
      (mem_polar_cone _ _).mp hy (Pi.single i 1) (by simp)
    simpa [dotProductEquiv] using hyi
  · rintro ⟨v, hv, rfl⟩
    change dotProductEquiv ℝ (Fin n) v ∈ polar_cone (Set.Ici (0 : Fin n → ℝ))
    rw [mem_polar_cone]
    intro x hx
    simpa [dotProductEquiv, zero_dotProduct] using
      dotProduct_le_dotProduct_of_nonneg_right hv hx

/-- The support function of the nonnegative orthant is the indicator of its
Euclidean-dual nonpositive orthant. -/
public theorem support_function_nonnegative_orthant_eq_indicator_nonpositive_dual_orthant
    (n : ℕ) :
    SupportFunction.support_function (Set.Ici (0 : Fin n → ℝ)) =
      δ_(dotProductEquiv ℝ (Fin n) '' Set.Iic (0 : Fin n → ℝ)) := by
  calc
    SupportFunction.support_function (Set.Ici (0 : Fin n → ℝ))
        = δ_(polar_cone (Set.Ici (0 : Fin n → ℝ))) :=
          _root_.support_function_eq_indicatorFunction_polarCone (Set.Ici (0 : Fin n → ℝ))
            (by
              rw [isCone_iff_smul_mem]
              intro a ha x hx i
              simpa using mul_nonneg ha (hx i))
            (by simp)
    _ = δ_(dotProductEquiv ℝ (Fin n) '' Set.Iic (0 : Fin n → ℝ)) := by
          congr 1
          simpa using polar_cone_nonnegative_orthant_eq_image_nonpositive_orthant n

/-- The support function of the nonnegative orthant equals the indicator of the
image of the nonpositive orthant under the dot-product equivalence to the dual space. -/
public theorem support_function_eq_indicator_nonpositive (n : ℕ) :
    SupportFunction.support_function (Set.Ici (0 : Fin n → ℝ)) =
      δ_(dotProductEquiv ℝ (Fin n) '' Set.Iic (0 : Fin n → ℝ)) :=
  support_function_nonnegative_orthant_eq_indicator_nonpositive_dual_orthant n

end NonnegativeOrthant

namespace EuclideanQuadrant

/-- The nonnegative orthant in `EuclideanSpace ℝ (Fin n)` is closed. -/
public theorem isClosed_nonnegativeOrthant (n : ℕ) :
    IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} := by
  rw [← range_euclideanQuadrant]
  exact (modelWithCornersEuclideanQuadrant n).isClosed_range

end EuclideanQuadrant
