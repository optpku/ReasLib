module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
public import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
public import ReasLib.Analysis.Convex.Conjugate.Indicator

@[expose] public section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Proposition 4.1: equations (4.2) and (4.3) identify the Fenchel conjugate of the indicator
function `δ_C` with the support function `σ_C`. -/
#check (_root_.conjugate_function_extendedIndicator_eq_support_function :
  ∀ (C : Set E), conjugate_function (δ_ C) = σ_ C)

/- Proposition 4.1: the Fenchel conjugate of `δ_C` at `y` is the support function `σ_C (y)`. -/
#check (_root_.conjugate_function_extendedIndicator_apply_eq_support_function :
  ∀ (C : Set E) (y : Module.Dual ℝ E), conjugate_function (δ_ C) y = (σ_ C) y)

end
