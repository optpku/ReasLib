import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Semicontinuity.Defs
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_30
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_1
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_3

import ReasLib.Analysis.Convex.EffectiveDomain
import ReasLib.Optimization.Algorithms.ProximalGradient.Trajectory

noncomputable section

universe u

open scoped Gradient

section CoeReal

variable {E : Type u} [NormedAddCommGroup E]

/- Definition 10.9: every point lies in the interior effective domain of a real-valued function
after its canonical lift to `EReal`. -/
#check (_root_.mem_interior_effective_domain_of_coe_real :
  ∀ (f : E → ℝ) (x : E),
    x ∈ interior (effective_domain (Function.toEReal f)))

#check (_root_.interior_effective_domain_point_of_real :
  ∀ (f : E → ℝ) (x : E),
    interior (effective_domain (Function.toEReal f)))

end CoeReal

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

#check (_root_.proximal_gradient_step_eq_singleton :
  ∀ (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : PosReal) (x : E),
    ∃ y : E, proximal_gradient_step f g x L = {y})

/- Definition 10.9: the proximal-gradient operator selects the unique point of the
proximal-gradient step for a proper lower semicontinuous convex function `g`. -/
#check (_root_.prox_grad_operator :
  ∀ (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] (L : PosReal),
    interior (effective_domain f) → E)

#check (_root_.prox_grad_operator_eq_singleton :
  ∀ (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : PosReal) (x : interior (effective_domain f)),
    proximal_gradient_step f g (x : E) L = {T[L, f, g] x})

#check (_root_.prox_gradient_operator :
  ∀ (f : E → ℝ) (g : E → EReal)
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (L : PosReal), E → E)

#check (_root_.prox_gradient_operator_apply :
  ∀ (f : E → ℝ) (g : E → EReal)
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (L : PosReal) (x : E),
    T[L; f, g] x = T[L, f.toEReal, g] (interior_effective_domain_point_of_real f x))

end
