module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

@[expose] public section

noncomputable section

namespace ReasLib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second Fréchet derivative of `f` at `x`, evaluated twice in the direction `u`. -/
abbrev secondDirectionalFDeriv (f : E → F) (x u : E) : F :=
  iteratedFDeriv ℝ 2 f x (fun _ ↦ u)

/-- The third Fréchet derivative of `f` at `x`, evaluated three times in the direction `u`. -/
abbrev thirdDirectionalFDeriv (f : E → F) (x u : E) : F :=
  iteratedFDeriv ℝ 3 f x (fun _ ↦ u)

end ReasLib
