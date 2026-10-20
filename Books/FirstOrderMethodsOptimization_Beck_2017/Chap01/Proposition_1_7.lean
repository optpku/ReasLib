module

public import ReasLib.Analysis.Normed.Dual

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E]

/- Proposition 1.7: the dual norm of `y ∈ E*` can be computed by maximizing the canonical pairing
over the unit sphere, not just over the closed unit ball. Equivalently, `‖y‖_*` is the greatest
value of `y x` for `x` on `Metric.sphere (0 : E) 1`. -/
#check (_root_.dualNorm_isGreatest_on_unit_sphere :
  ∀ (y : Module.Dual ℝ E), IsGreatest (y '' Metric.sphere (0 : E) 1) (dualNorm y))
