module

public import ReasLib.Analysis.InnerProductSpace.AveragedMap
public import ReasLib.Analysis.InnerProductSpace.MonotoneOperator

public section

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A firmly nonexpansive map on a subset of a real inner product space defines a monotone
singleton-valued operator. -/
theorem ofFunction_isMonotone_of_firmlyNonexpansiveOn {D : Set H} {T : D → H}
    (hT : SubtypeFirmness.FirmlyNonexpansiveOn D T) :
    (ofFunction D T).IsMonotone := by
  exact ofFunction_isMonotone_iff.2 (SubtypeFirmness.FirmlyNonexpansiveOn.monotone hT)

/-- If a map on a subset of a real inner product space is `α`-averaged with `α ≤ 1 / 2`,
then its associated singleton-valued operator is monotone. -/
theorem ofFunction_isMonotone_of_averagedWith_le_half {D : Set H} {α : ℝ} {T : D → H}
    (hT : AveragedWith α T) (hα : α ≤ (1 / 2 : ℝ)) :
    (ofFunction D T).IsMonotone := by
  exact ofFunction_isMonotone_iff.2 (AveragedWith.monotone_of_le_half hT hα)

end SetValuedOperator
