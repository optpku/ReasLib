module

public import ReasLib.Analysis.Matrix.SchattenOne
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
import Mathlib.Order.Bounds.Image

public section

open Matrix

namespace RealSymmetricMatrixSpace

variable {n : ℕ}

/-- At a real symmetric matrix `X`, the real value of the Frobenius support function of the
symmetric Schatten one unit ball is the supremum of `trace (X * U)` over matrices `U` in the ball. -/
theorem supportFunction_toReal_schattenOneUnitBall_eq_sSup_trace
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (SupportFunction.support_function_primal (symmetricSchattenOneUnitBall n) X).toReal =
      sSup ((fun U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
        Matrix.trace (X.val * U.val)) '' symmetricSchattenOneUnitBall n) := by
  let traceSet : Set ℝ :=
    (fun U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
      Matrix.trace (X.val * U.val)) '' symmetricSchattenOneUnitBall n
  have hgreatest : IsGreatest traceSet (spectralRadius ℝ X.val).toReal :=
    isGreatest_traceImage_schattenOneUnitBall X
  have hpair (U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
      inner ℝ U X = Matrix.trace (X.val * U.val) :=
    frobeniusInner_eq_trace_mul U X
  have himage :
      (fun U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
        (inner ℝ U X : EReal)) '' symmetricSchattenOneUnitBall n =
        (fun y : ℝ ↦ (y : EReal)) '' traceSet := by
    dsimp only [traceSet]
    rw [Set.image_image]
    simp only [hpair]
  have hgreatestEReal :
      IsGreatest ((fun y : ℝ ↦ (y : EReal)) '' traceSet)
        ((spectralRadius ℝ X.val).toReal : EReal) :=
    (EReal.coe_strictMono.map_isGreatest).2 hgreatest
  rw [SupportFunction.support_function_primal_apply_eq_sSup, himage, hgreatestEReal.csSup_eq,
    EReal.toReal_coe]
  exact hgreatest.csSup_eq.symm

/-- The real spectral radius of a real symmetric matrix equals the real value of the Frobenius
support function of the symmetric Schatten one unit ball in that matrix's direction. -/
theorem spectralRadius_toReal_eq_supportFunction_schattenOneUnitBall
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (spectralRadius ℝ X.val).toReal =
      (SupportFunction.support_function_primal (symmetricSchattenOneUnitBall n) X).toReal := by
  rw [supportFunction_toReal_schattenOneUnitBall_eq_sSup_trace]
  exact (isGreatest_traceImage_schattenOneUnitBall X).csSup_eq.symm

end RealSymmetricMatrixSpace
