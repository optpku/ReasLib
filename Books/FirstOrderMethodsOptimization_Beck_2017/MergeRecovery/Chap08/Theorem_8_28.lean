import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_12
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_7
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_8
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_24
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_28
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap08.Algorithm_8_3
import Mathlib.Analysis.Convex.Jensen
import Mathlib.NumberTheory.Harmonic.Bounds
import ReasLib.MergeRecovery.PrivateAccess

universe u

open InnerProductSpace (toDualMap)
open scoped BigOperators

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
variable (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
variable (h_bound : SubgradientNormBoundOn f C)
variable (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C)

local notation "x[" k "]" =>
  projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
    h_problem.feasible_convex g t x0 k
local notation "x̄" =>
  projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
    h_problem.feasible_convex g t x0
local notation "x̄[" k "]" => x̄ k

/- Theorem 8.28 is `source-facing`: it gives the explicit `O(log k / √k)` convergence rate for
the concrete projected-subgradient iterates under the textbook's dynamic stepsize rule. Domain
sampling against the nearby Chapter 8 API shows that the right owner abstractions are the
projected iterate sequence `projected_subgradient_method`, the running-best value
`best_achieved_function_value`, the standing problem class `IsConstrainedConvexProblem`, and the
bound package `SubgradientNormBoundOn`. The averaged iterate `x^(k)` is a genuine textbook object,
and its normalization uses the concrete stepsize prefix sums `T_k = ∑_{n=0}^k t_n`, so both are
exposed directly rather than via an existential or package wrapper. -/

/- The textbook dynamic stepsize from Theorem 8.28: use `1 / L` when the chosen subgradient
vanishes, and otherwise use `1 / (‖v‖ √(k + 1))`. -/
namespace ProjectedSubgradientErgodicNotation

/- Scoped notation for the projected-subgradient stepsize prefix sums `T_k = ∑_{n=0}^k t_n`. -/
end ProjectedSubgradientErgodicNotation

open scoped ProjectedSubgradientErgodicNotation

local notation "T_" k => (T[t](k))

/- The initial stepsize prefix sum is `T_0 = t_0`. -/
namespace ProjectedSubgradientErgodicNotation

/- Scoped notation for the projected-subgradient weighted averages `x^(k)` from Theorem 8.28. -/
end ProjectedSubgradientErgodicNotation

local notation "x^(" k ")" => x^[h_problem, g, t, x0](k)

/- Evaluating the stepsize-weighted average iterate at `k` gives the normalized weighted sum
`T_k⁻¹ • ∑_{n=0}^k t_n x^n`. -/
private def source0_dynamicHarmonicPrefixSum (k : ℕ) : ℝ :=
  Finset.sum (Finset.range (k + 1)) fun n ↦ 1 / (n + 1 : ℝ)

/- Helper for Theorem 8.28: the prefix inverse-square-root sum `∑_{n=0}^k 1 / √(n + 1)` used in
the final denominator estimate. -/
private def source0_dynamicInverseSqrtPrefixSum (k : ℕ) : ℝ :=
  Finset.sum (Finset.range (k + 1)) fun n ↦ 1 / Real.sqrt (n + 1 : ℝ)

/- Helper for Theorem 8.28: the localized harmonic prefix sum is bounded by `1 + log (k + 1)`. -/
end
