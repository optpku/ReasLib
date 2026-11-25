module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

/-- An affine map between real normed vector spaces is smooth if its domain is
finite-dimensional. -/
theorem AffineMap.contDiff_of_finiteDimensional
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ᵃ[ℝ] F) :
    ContDiff ℝ ⊤ a := by
  let a' : E →ᴬ[ℝ] F := { a with cont := a.continuous_of_finiteDimensional }
  exact a'.contDiff
