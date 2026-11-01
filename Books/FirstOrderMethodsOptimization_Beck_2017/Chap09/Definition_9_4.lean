import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_12
import ReasLib.Optimization.Problems.CompositeProblem

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check (_root_.IsCompositeConvexMinimizationProblem :
  (f g : E → EReal) → (XStar : Set E) → (FOpt : ℝ) → Prop)

/- Definition 9.4: the composite mirror-descent assumptions combine the core composite-convex
minimization assumptions with a positive uniform bound on every continuous-dual subgradient of
`f` at each point of `effective_domain g`. -/
#check (_root_.IsCompositeMirrorDescentProblem :
  (f g : E → EReal) → (XStar : Set E) → (FOpt Lf : ℝ) → Prop)

#check (_root_.instFactCompositeOptimalSetNonemptyAndOptimalValueIsGLB :
  ∀ {f g : E → EReal} {XStar : Set E} {FOpt : ℝ}
    [h : IsCompositeConvexMinimizationProblem f g XStar FOpt],
    Fact (XStar.Nonempty ∧ IsGLB (Set.range (fun x ↦ f x + g x)) (FOpt : EReal)))

#check (_root_.IsCompositeMirrorDescentProblem.subgradientNormBoundOn :
  ∀ {f g : E → EReal} {XStar : Set E} {FOpt Lf : ℝ}
    (h : IsCompositeMirrorDescentProblem f g XStar FOpt Lf),
    SubgradientNormBoundOn f (effective_domain g))

#check (_root_.instFactCompositeOptimalSetNonemptyOptimalValueIsGLBAndLfPos :
  ∀ {f g : E → EReal} {XStar : Set E} {FOpt Lf : ℝ}
    [h : IsCompositeMirrorDescentProblem f g XStar FOpt Lf],
    Fact (XStar.Nonempty ∧ IsGLB (Set.range (fun x ↦ f x + g x)) (FOpt : EReal) ∧ 0 < Lf))

end
