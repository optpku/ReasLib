import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2_1
import Mathlib.Analysis.Convex.Cone.Extension

import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
import ReasLib.Analysis.Convex.Subdifferential.DirectionalDerivative

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Helper for Definition 3.9: at an interior effective-domain point of a proper convex function,
every directional derivative is represented by a real number. -/
#check (directionalDerivative_eq_coe_toReal_at_interior_point :
    ∀ {f : E → EReal} [IsProperExtendedRealFunction f] {x v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)),
    directional_derivative f x v = ((directional_derivative f x v).toReal : EReal))

/- Helper for Definition 3.9: the real-valued directional derivative is subadditive in the
direction variable. -/
#check (directionalDerivativeToReal_add_le_at_interior_point :
    ∀ {f : E → EReal} [IsProperExtendedRealFunction f] {x u v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)),
    (directional_derivative f x (u + v)).toReal ≤
      (directional_derivative f x u).toReal + (directional_derivative f x v).toReal)

/- Helper for Definition 3.9: the real-valued function
`v ↦ (directional_derivative f x v).toReal` satisfies the sublinear hypotheses needed for
Hahn-Banach. -/
#check (directionalDerivativeToRealSublinear :
    ∀ {f : E → EReal} [IsProperExtendedRealFunction f] {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)),
    (∀ a : ℝ, 0 < a → ∀ v : E,
        (directional_derivative f x (a • v)).toReal =
          a * (directional_derivative f x v).toReal) ∧
      ∀ u v : E,
        (directional_derivative f x (u + v)).toReal ≤
          (directional_derivative f x u).toReal + (directional_derivative f x v).toReal)

/- Helper for Definition 3.9: Hahn-Banach provides a dominated linear functional that attains the
directional derivative in any nonzero direction. -/
#check (existsDominatedLinearFunctional_eqDirectionalDerivative :
    ∀ {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) (hd : d ≠ 0),
    ∃ g : Module.Dual ℝ E,
      (∀ v : E, g v ≤ (directional_derivative f x v).toReal) ∧
        ((g d : ℝ) : EReal) = directional_derivative f x d)

/- Helper for Definition 3.9: any linear functional dominated by the real-valued directional
derivative belongs to the subdifferential. -/
#check (dominatedLinearFunctional_memSubdifferential :
    ∀ {f : E → EReal} [IsProperExtendedRealFunction f] {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E}
    (hg_dom : ∀ v : E, g v ≤ (directional_derivative f x v).toReal),
    g ∈ ∂f(x))

/- Helper for Definition 3.9: every subgradient pairing is bounded above by the directional
derivative. -/
#check (subgradientPairing_leDirectionalDerivative :
    ∀ {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)),
    (g d : EReal) ≤ directional_derivative f x d)

/- Definition 3.9: for a proper convex extended-real-valued function, the directional derivative
at an interior point of the effective domain is the maximum of the subgradient pairings `g d` over
all `g ∈ ∂f(x)`, expressed as an `IsGreatest` statement on the image of `∂f(x)` under
`g ↦ g d`. -/
#check (directional_derivative_isGreatest_subgradient_pairings_at_interior_point :
    ∀ {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)),
    IsGreatest ((fun g : Module.Dual ℝ E ↦ (g d : EReal)) '' ∂f(x))
      (directional_derivative f x d))

/-- Every subgradient pairing at an interior effective-domain point is bounded above by the
directional derivative from Definition 3.9. -/
theorem subgradient_pairing_le_directional_derivative_at_interior_point
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    (g d : EReal) ≤ directional_derivative f x d := by
  exact
    (directional_derivative_isGreatest_subgradient_pairings_at_interior_point
      hconvex hx).2 ⟨g, hg, rfl⟩

/- The maximum in Definition 3.9 is attained by a subgradient in `∂f(x)`. -/
#check (exists_subgradient_pairing_eq_directional_derivative_at_interior_point :
    ∀ {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)),
    ∃ g ∈ ∂f(x), (g d : EReal) = directional_derivative f x d)

end
