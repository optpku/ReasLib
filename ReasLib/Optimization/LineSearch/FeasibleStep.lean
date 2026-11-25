module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Optimization.LineSearch.Profile
public import ReasLib.Optimization.Optimality.FeasibleDirection

@[expose] public section

namespace LineSearch

section ExactStep

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The positive parameters on the ray from `x` in direction `d` whose trial points lie in `X`. -/
def positiveFeasibleSteps (x d : E) (X : Set E) : Set ℝ :=
  {a : ℝ | 0 < a ∧ x + a • d ∈ X}

/-- An exact feasible step follows a feasible direction, has positive parameter and a trial point
in `X`, and minimizes the affine-ray objective among all positive feasible steps. -/
def IsFeasibleExactStep (f : E → ℝ) (X : Set E) (x d : E) (a : ℝ) : Prop :=
  IsFeasibleDirectionAt X x d ∧
    a ∈ positiveFeasibleSteps x d X ∧
      IsMinOn (LineSearch.profile f x d) (positiveFeasibleSteps x d X) a

namespace IsFeasibleExactStep

variable {f : E → ℝ} {X : Set E} {x d : E} {a : ℝ}

/-- An exact feasible step has positive parameter. -/
theorem pos (h : IsFeasibleExactStep f X x d a) : 0 < a :=
  h.2.1.1

/-- The trial point of an exact feasible step lies in `X`. -/
theorem add_smul_mem (h : IsFeasibleExactStep f X x d a) : x + a • d ∈ X :=
  h.2.1.2

/-- An exact feasible step minimizes the affine-ray profile over the positive feasible steps. -/
theorem isMinOn (h : IsFeasibleExactStep f X x d a) :
    IsMinOn (LineSearch.profile f x d) (positiveFeasibleSteps x d X) a :=
  h.2.2

end IsFeasibleExactStep

end ExactStep

section GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A feasible gradient descent direction is nonzero, stays in `X` on a positive initial
segment from `x`, and has a strictly negative pairing with the objective gradient at `x`. -/
def IsFeasibleGradientDescent (f : E → ℝ) (x : E) (X : Set E) (d : E) : Prop :=
  IsFeasibleDirectionAt X x d ∧ inner ℝ (gradient f x) d < 0

/-- The direction paired with the objective gradient is strictly negative. -/
theorem IsFeasibleGradientDescent.descent
    {f : E → ℝ} {x : E} {X : Set E} {d : E}
    (h : IsFeasibleGradientDescent f x X d) : inner ℝ d (gradient f x) < 0 := by
  rw [real_inner_comm (gradient f x) d]
  exact h.2

end GradientDescent

end LineSearch
