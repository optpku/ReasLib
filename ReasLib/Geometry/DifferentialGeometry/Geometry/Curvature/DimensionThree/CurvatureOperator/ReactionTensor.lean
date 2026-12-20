/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Components.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorCone
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Reaction
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Coordinates.Expansion

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable {x : M}

theorem tensor04StandardAt_eq_curvatureTensorEval3_of_components
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : Tensor04At (I := I) (M := M) x)
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Real)
    (hcomp : ∀ a b c d,
      tensor04StandardAt (I := I) (M := M) A
        (basis a) (basis b) (basis c) (basis d) = R a b c d)
    (v w z u : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) A v w z u =
      DifferentialGeometry.Dim3Reaction.curvatureTensorEval3 R
        (fun a ↦ basis.coord a v) (fun a ↦ basis.coord a w)
        (fun a ↦ basis.coord a z) (fun a ↦ basis.coord a u) := by
  unfold tensor04StandardAt
  rw [tensor0S_apply_eq_sum (I := I) basis A (vec4 (I := I) v w z u)]
  rw [sum_slots4]
  unfold DifferentialGeometry.Dim3Reaction.curvatureTensorEval3
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  have hcomp' : component0S (I := I) basis A (slots4 a b c d) =
      R a b c d := by
    rw [component0S_apply]
    change A (fun i ↦ basis (slots4 a b c d i)) = R a b c d
    rw [← hcomp a b c d]
    unfold tensor04StandardAt
    congr 1
    funext i
    fin_cases i <;> simp [slots4, vec4]
  rw [hcomp']
  rw [Fin.prod_univ_four]
  simp [slots4, vec4]
  ring

theorem algebraicCurvatureOperatorQuadraticEval_eq_curvatureOperatorQuadraticEval3_of_components
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Real)
    (hcomp : ∀ a b c d,
      tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)
        (basis a) (basis b) (basis c) (basis d) = R a b c d)
    {n : Nat} (c : Fin n → Real)
    (v w : Fin n → TangentSpace I x) :
    algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c v w =
      DifferentialGeometry.Dim3Reaction.curvatureOperatorQuadraticEval3 R c
        (fun i a ↦ basis.coord a (v i))
        (fun i a ↦ basis.coord a (w i)) := by
  unfold algebraicCurvatureOperatorQuadraticEval
    DifferentialGeometry.Dim3Reaction.curvatureOperatorQuadraticEval3
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [tensor04StandardAt_eq_curvatureTensorEval3_of_components basis
    (A : Tensor04At (I := I) (M := M) x) R hcomp]

theorem algebraicCurvatureOperatorNonnegative_of_components_eq_rm
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (K12 K13 K23 : Real) (h12 : 0 ≤ K12) (h13 : 0 ≤ K13) (h23 : 0 ≤ K23)
    (hcomp : ∀ a b c d,
      tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)
        (basis a) (basis b) (basis c) (basis d) =
          DifferentialGeometry.Dim3Reaction.rm
            (DifferentialGeometry.Dim3Reaction.ricciFromSectional3 K12 K13 K23)
            a b c d) :
    A ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
  apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
  intro n c v w
  rw [algebraicCurvatureOperatorQuadraticEval_eq_curvatureOperatorQuadraticEval3_of_components
    basis A _ hcomp]
  exact DifferentialGeometry.Dim3Reaction.curvatureOperatorQuadraticEval3_rm_nonneg
    K12 K13 K23 h12 h13 h23 c _ _

theorem algebraicCurvatureOperatorNonnegative_of_components_eq_reaction
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (K12 K13 K23 : Real) (h12 : 0 ≤ K12) (h13 : 0 ≤ K13) (h23 : 0 ≤ K23)
    (hcomp : ∀ a b c d,
      tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)
        (basis a) (basis b) (basis c) (basis d) =
          DifferentialGeometry.Dim3Reaction.curvatureTensorReaction3
            K12 K13 K23 a b c d) :
    A ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
  apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
  intro n c v w
  rw [algebraicCurvatureOperatorQuadraticEval_eq_curvatureOperatorQuadraticEval3_of_components
    basis A _ hcomp]
  exact DifferentialGeometry.Dim3Reaction.curvatureOperatorQuadraticEval3_reaction_nonneg
    K12 K13 K23 h12 h13 h23 c _ _

end DifferentialGeometry.Geometry.Curvature
