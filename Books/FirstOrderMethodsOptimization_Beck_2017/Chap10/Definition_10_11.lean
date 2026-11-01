import ReasLib.Optimization.Algorithms.Stepsize.ProximalGradient
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7

#check (ProximalGradientConstantStepsizeParameter : NNReal → Type)

/- Definition 10.11: for an admissible parameter `barL ∈ (L_f / 2, ∞)`, the constant stepsize
strategy is the canonical constant map on `ℕ` with value `barL`. -/
#check (ProximalGradientConstantStepsizeParameter.lower_bound :
  ∀ {Lf : NNReal} (barL : ProximalGradientConstantStepsizeParameter Lf),
    (Lf : ℝ) / 2 < (barL : ℝ))

#check (Function.const ℕ : PosReal → ℕ → PosReal)
