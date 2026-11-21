module

public import ReasLib.Optimization.LineSearch.Profile
public import Mathlib.Order.Filter.Extr

public section

namespace LineSearch

universe u

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]

/-- A step size `τ` solves the line-search problem
`min_{σ > 0} J (f_v + σ • p_v)` when it is positive and minimizes the
line-search profile on the positive ray. -/
@[expose]
def IsExactStep (J : X → ℝ) (f_v p_v : X) (τ : ℝ) : Prop :=
  0 < τ ∧ IsMinOn (profile J f_v p_v) (Set.Ioi (0 : ℝ)) τ

/-- An exact line-search step is exactly a positive minimizer of the
profile on `Set.Ioi (0 : ℝ)`. -/
theorem isExactStep_iff {J : X → ℝ} {f_v p_v : X} {τ : ℝ} :
    IsExactStep J f_v p_v τ ↔
      0 < τ ∧ IsMinOn (profile J f_v p_v) (Set.Ioi (0 : ℝ)) τ :=
  Iff.rfl

/-- An exact line-search step is strictly positive. -/
theorem IsExactStep.pos {J : X → ℝ} {f_v p_v : X} {τ : ℝ}
    (hτ : IsExactStep J f_v p_v τ) :
    0 < τ :=
  hτ.1

/-- An exact line-search step belongs to the positive ray `Set.Ioi (0 : ℝ)`. -/
theorem IsExactStep.mem_Ioi {J : X → ℝ} {f_v p_v : X} {τ : ℝ}
    (hτ : IsExactStep J f_v p_v τ) :
    τ ∈ Set.Ioi (0 : ℝ) :=
  hτ.1

/-- At an exact line-search step, the profile attains its minimum over the positive ray. -/
theorem IsExactStep.isMinOn {J : X → ℝ} {f_v p_v : X} {τ : ℝ}
    (hτ : IsExactStep J f_v p_v τ) :
    IsMinOn (profile J f_v p_v) (Set.Ioi (0 : ℝ)) τ :=
  hτ.2

/-- At each iterate `f v`, the step size `τ v` is positive and minimizes
`σ ↦ J (f v + σ • p v)` over the positive ray. -/
abbrev IsExactSchedule {H : Type u}
    [AddCommGroup H] [Module ℝ H]
    (J : H → ℝ) (f p : ℕ → H) (τ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ,
    LineSearch.IsExactStep J (f v) (p v) (τ v)

end LineSearch
