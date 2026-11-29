module

public import Mathlib.Analysis.Normed.Operator.Basic

public section

namespace FilterRegularization

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The semidiscrete semistochastic data model is the noisy data equation `d = K fTrue + η`. -/
abbrev HasSemistochasticDataModel (K : H →L[ℝ] F) (fTrue : H) (d η : F) : Prop :=
  d = K fTrue + η

/-- The semistochastic data model holds exactly when the datum is the forward image
of the true input plus the additive noise. -/
@[simp] theorem hasSemistochasticDataModel_iff
    (K : H →L[ℝ] F) (fTrue : H) (d η : F) :
    HasSemistochasticDataModel K fTrue d η ↔ d = K fTrue + η :=
  Iff.rfl

end FilterRegularization
