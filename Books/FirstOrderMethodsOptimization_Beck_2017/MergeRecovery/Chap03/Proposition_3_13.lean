import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_13
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ReasLib.MergeRecovery.PrivateAccess

open Matrix
open scoped Gradient Matrix

noncomputable section

section

variable {m : ℕ}

variable (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.PosDef)

/- Proposition 3.13 is a `bridge/view` item in the chapter calculus API. The source-facing input is
the Euclidean Fréchet derivative represented by `D`, while the weighted Hilbert-space owners are
kept internal and exposed through the reusable source-facing bridges `Matrix.HasQGradientAt` and
`Matrix.qGradient`. -/

-- Proof sketch: under the `H`-weighted inner product, the derivative functional `v ↦ dotProduct D
-- v` is exactly the Riesz image of `(H⁻¹).mulVec D`. First transfer the Euclidean `HasFDerivAt`
-- hypothesis to the equivalent `H`-weighted norm, then apply the `HasFDerivAt`/`HasGradientAt`
-- bridge in that weighted inner-product structure, where completeness is inferred from finite
-- dimensionality.
-- Semantic recall: mathlib provides `HasFDerivAt.hasGradientAt`,
-- `HasGradientAt.hasFDerivAt`, and `HasGradientAt.gradient` as the canonical bridge between
-- Fréchet derivatives and gradients.

/- Helper for Proposition 3.13: a separate type alias lets the weighted norm coexist with the
ambient Euclidean norm on `ℝ^m`. -/
private def source0_WeightedSpace (_H : Matrix (Fin m) (Fin m) ℝ) (_hH : _H.PosDef) : Type :=
  Fin m → ℝ

/- Helper for Proposition 3.13: the weighted alias inherits the norm induced by the positive
definite matrix. -/
private instance source0_weightedSpaceNormedAddCommGroup
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) :
    NormedAddCommGroup (source0_WeightedSpace Q hQ) :=
  Q.toNormedAddCommGroup hQ

/- Helper for Proposition 3.13: the weighted alias carries the `Q`-inner product. -/
private instance source0_weightedSpaceInnerProductSpace
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) :
    InnerProductSpace ℝ (source0_WeightedSpace Q hQ) :=
  Q.toInnerProductSpace hQ.posSemidef

/- Helper for Proposition 3.13: the weighted alias is still finite-dimensional over `ℝ`. -/
private instance source0_weightedSpaceFiniteDimensional
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) :
    FiniteDimensional ℝ (source0_WeightedSpace Q hQ) := by
  dsimp [source0_WeightedSpace]
  infer_instance

private noncomputable abbrev source0_weightedToEuclidean :
    source0_WeightedSpace H hH ≃L[ℝ] (Fin m → ℝ) :=
  { toLinearEquiv := show source0_WeightedSpace H hH ≃ₗ[ℝ] (Fin m → ℝ) from LinearEquiv.refl ℝ _
    continuous_toFun := (show source0_WeightedSpace H hH →ₗ[ℝ] (Fin m → ℝ) from LinearMap.id)
      |>.continuous_of_finiteDimensional
    continuous_invFun := (show (Fin m → ℝ) →ₗ[ℝ] source0_WeightedSpace H hH from LinearMap.id)
      |>.continuous_of_finiteDimensional }

namespace Matrix

/- `HasGradientAt` computed in the `Q`-inner product induced by
`Matrix.toInnerProductSpace`. -/
end Matrix

/- Helper for Proposition 3.13: in the `H`-weighted geometry, the Riesz functional of
`(H⁻¹).mulVec D` is the Euclidean dot-product functional represented by `D`. -/
end
