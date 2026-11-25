module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import ReasLib.Analysis.SetValuedOperator

@[expose] public section

universe u v

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NormedField 𝕜]
variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

/-- The singleton-valued set-valued operator associated with a bounded linear map. This is the
singleton conversion `Function.toSetValuedOperator` applied to the underlying function. -/
abbrev toSetValuedOperator (T : X →L[𝕜] Y) : SetValuedOperator X Y :=
  Function.toSetValuedOperator T

end ContinuousLinearMap
