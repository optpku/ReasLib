module

public import FirstOrderMethodsOptimization_Beck_2017.Chap01.Lemma_1_1
public import Mathlib.Tactic.Recall
public import ReasLib.Analysis.Normed.Dual

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Definition 1.42: the dual norm on `E*` is the canonical declaration `dualNorm`,
defined as the operator norm of the associated continuous linear functional. -/
#check (dualNorm : Module.Dual ℝ E → ℝ)

/- Definition 1.42: the dual norm is the greatest value of the canonical pairing on the
closed unit ball. -/
#check (dualNorm_isGreatest_on_closedBall :
    ∀ (y : Module.Dual ℝ E),
      IsGreatest (y '' Metric.closedBall (0 : E) 1) (dualNorm y))

/- Definition 1.42: a vector in the closed unit ball attains the dual norm. -/
#check (exists_dualNorm_eq_apply :
    ∀ (y : Module.Dual ℝ E), ∃ x : E, ‖x‖ ≤ 1 ∧ dualNorm y = y x)
