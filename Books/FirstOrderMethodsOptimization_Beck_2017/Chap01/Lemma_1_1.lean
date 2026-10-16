module

public import FirstOrderMethodsOptimization_Beck_2017.Chap01.LinearMapFiniteDimensionalNorm
public import ReasLib.Analysis.Normed.Dual

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Lemma 1.1 [dual norm]: the dual norm of a linear functional `y : E* = Module.Dual ℝ E` is
realized as the operator norm of the associated continuous linear functional. -/
#check (dualNorm : Module.Dual ℝ E → ℝ)

/- Lemma 1.1 [dual norm equals the operator norm]: `dualNorm y` agrees with the operator norm
`‖y.toContinuousLinearMap‖`. -/
#check (dualNorm_eq_toContinuousLinearMap_norm :
    ∀ (y : Module.Dual ℝ E), dualNorm y = ‖y.toContinuousLinearMap‖)

/- Lemma 1.1 [generalized Cauchy--Schwarz inequality]: the canonical pairing between
`y : E* = Module.Dual ℝ E` and `x : E` satisfies `|y x| ≤ dualNorm y * ‖x‖`. -/
#check (abs_apply_le_dual_norm_mul_norm :
    ∀ (y : Module.Dual ℝ E) (x : E), |y x| ≤ dualNorm y * ‖x‖)

end

end
