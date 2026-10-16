import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_12.Spaces
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1d3e017b2d8bf3daaf489adb



noncomputable section

namespace TwoDimensionalTV

/-  The primal matrix space `ℝ^(m × n)` used in the Chapter 12 two-dimensional TV model. -/

abbrev recovered_0 (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-  The horizontal dual block space `ℝ^(m × (n - 1))`. -/

example : @TwoDimensionalTV.recovered_0 = @_root_.TwoDimensionalTV.MatrixSpace := rfl
#print axioms TwoDimensionalTV.recovered_0
abbrev MatrixSpace := @TwoDimensionalTV.recovered_0

abbrev recovered_1 (m n : ℕ) := MatrixSpace m (n - 1)

/-  The vertical dual block space `ℝ^((m - 1) × n)`. -/

example : @TwoDimensionalTV.recovered_1 = @_root_.TwoDimensionalTV.HorizontalSpace := rfl
#print axioms TwoDimensionalTV.recovered_1
abbrev HorizontalSpace := @TwoDimensionalTV.recovered_1

abbrev recovered_2 (m n : ℕ) := MatrixSpace (m - 1) n

/-  The canonical `L²` product owner for the Chapter 12 TV dual pair `(p, q)`. -/

example : @TwoDimensionalTV.recovered_2 = @_root_.TwoDimensionalTV.VerticalSpace := rfl
#print axioms TwoDimensionalTV.recovered_2
abbrev VerticalSpace := @TwoDimensionalTV.recovered_2

abbrev recovered_3 (m n : ℕ) := WithLp 2 (HorizontalSpace m n × VerticalSpace m n)


example : @TwoDimensionalTV.recovered_3 = @_root_.TwoDimensionalTV.DualSpace := rfl
#print axioms TwoDimensionalTV.recovered_3
abbrev DualSpace := @TwoDimensionalTV.recovered_3

instance recovered_4 (m n : ℕ) :
    NormedAddCommGroup (MatrixSpace m n) :=
  Matrix.frobeniusNormedAddCommGroup


example : @TwoDimensionalTV.recovered_4 = @_root_.TwoDimensionalTV.matrixSpaceNormedAddCommGroup := rfl
#print axioms TwoDimensionalTV.recovered_4
abbrev matrixSpaceNormedAddCommGroup := @TwoDimensionalTV.recovered_4

instance recovered_5 (m n : ℕ) :
    NormedSpace ℝ (MatrixSpace m n) :=
  Matrix.frobeniusNormedSpace


example : @TwoDimensionalTV.recovered_5 = @_root_.TwoDimensionalTV.matrixSpaceNormedSpace := rfl
#print axioms TwoDimensionalTV.recovered_5
abbrev matrixSpaceNormedSpace := @TwoDimensionalTV.recovered_5

instance recovered_6 (m n : ℕ) :
    InnerProductSpace ℝ (MatrixSpace m n) :=
  Matrix.frobeniusInnerProductSpace


example : @TwoDimensionalTV.recovered_6 = @_root_.TwoDimensionalTV.matrixSpaceInnerProductSpace := rfl
#print axioms TwoDimensionalTV.recovered_6
abbrev matrixSpaceInnerProductSpace := @TwoDimensionalTV.recovered_6
end TwoDimensionalTV


end


end Recovery_F_1d3e017b2d8bf3daaf489adb
