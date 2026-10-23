import ReasLib.Analysis.Optimization.CompositeProblem
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 10.3: the smooth composite minimization assumptions for the objective
`composite_model_objective f g = f + g`, with optimizer set `XStar`, optimal value `FOpt`,
and smoothness constant `Lf`. -/
#check (IsCompositeSmoothMinimizationProblem :
  (E → EReal) → (E → EReal) → Set E → ℝ → NNReal → Prop)

variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}

#check (IsCompositeSmoothMinimizationProblem.f_effective_domain_nonempty :
  IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf →
    (effective_domain f).Nonempty)

#check (IsCompositeSmoothMinimizationProblem.f_proper :
  IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf →
    IsProperExtendedRealFunction f)

#check (IsCompositeSmoothMinimizationProblem.instIsProperExtendedRealFunctionOfIsCompositeSmoothMinimizationProblem :
  IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf →
    IsProperExtendedRealFunction f)

#check (IsCompositeSmoothMinimizationProblem.instIsProperExtendedRealFunctionRight :
  IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf →
    IsProperExtendedRealFunction g)

#check (IsCompositeSmoothMinimizationProblem.instFactLowerSemicontinuousRightOfIsCompositeSmoothMinimizationProblem :
  IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf →
    Fact (LowerSemicontinuous g))

#check (IsCompositeSmoothMinimizationProblem.instFactIsConvexFunctionRightOfIsCompositeSmoothMinimizationProblem :
  IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf →
    Fact (is_convex_function g))

end
