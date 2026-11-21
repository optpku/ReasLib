module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import ReasLib.Analysis.Sequence.L1

public section

universe u

namespace ContinuousLinearMap

/-- The transpose of a continuous linear map from `L1Seq`, defined by precomposition on
continuous linear functionals. -/
noncomputable def paperTranspose {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : L1Seq →L[ℝ] E) : StrongDual ℝ E →L[ℝ] StrongDual ℝ L1Seq :=
  ContinuousLinearMap.precomp ℝ T

/-- Evaluating the transpose of a continuous linear map amounts to precomposing the
functional with that map. -/
@[simp]
theorem paperTranspose_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : L1Seq →L[ℝ] E) (φ : StrongDual ℝ E) (a : L1Seq) :
    T.paperTranspose φ a = φ (T a) := by
  rfl

end ContinuousLinearMap
