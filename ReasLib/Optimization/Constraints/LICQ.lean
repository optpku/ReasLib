module

public import ReasLib.Optimization.Constraints.ActiveSet
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

noncomputable section

namespace ConstraintQualification

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type v}

/-- The linear independence constraint qualification at `f` holds when the
gradients of the constraints indexed by `active f` are linearly independent. -/
def LicqAt (c : ι → H → ℝ) (active : H → Set ι) (f : H) : Prop :=
  LinearIndepOn ℝ (fun i ↦ gradient (c i) f) (active f)

/-- `LicqAt c active f` is exactly the linear independence of the active
constraint gradients at `f`. -/
theorem licqAt_iff (c : ι → H → ℝ) (active : H → Set ι) (f : H) :
    LicqAt c active f ↔
      LinearIndepOn ℝ (fun i ↦ gradient (c i) f) (active f) := Iff.rfl

/-- A point `f` is regular for `c` when LICQ holds for the constraints with `c i f = 0`. -/
abbrev IsRegularPoint (c : ι → H → ℝ) (f : H) : Prop :=
  LicqAt c (ActiveSet.active c) f

/-- A point `f` is regular for `c` exactly when LICQ holds for the zero-level selector
`ActiveSet.active c`. -/
theorem isRegularPoint_iff_licqAt
    (c : ι → H → ℝ) (f : H) :
    IsRegularPoint c f ↔ LicqAt c (ActiveSet.active c) f := Iff.rfl

/-- A regular point is characterized by the linear independence of the active
constraint gradients at that point. -/
theorem isRegularPoint_iff (c : ι → H → ℝ) (f : H) :
    IsRegularPoint c f ↔
      LinearIndepOn ℝ (fun i ↦ gradient (c i) f) (ActiveSet.active c f) := Iff.rfl

end ConstraintQualification
