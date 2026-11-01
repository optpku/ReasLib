module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Normed.FunctionSeries
public import ReasLib.Analysis.SpecificLimits.GeometricSeries
public import ReasLib.MergeRecovery.PrivateAccess

@[expose] public section

section

namespace ReasLib

/- The geometric series term function on `(-1,1)` given by `x ↦ x^n`. -/
private noncomputable def source0_geometricSeries_xNValue (N : ℕ) : ℝ :=
  1 - 1 / (2 : ℝ) ^ (N + 1)

/- The number `1 - 1/2^(N+1)` is at least one half. -/
end ReasLib
