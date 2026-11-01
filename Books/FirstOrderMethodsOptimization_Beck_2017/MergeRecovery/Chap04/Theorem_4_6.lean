import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_8
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Theorem 4.6 is `source-facing` in the chapter Fenchel-duality API. Its owner declarations are
 already upstream: `effective_domain` from Definition 2.1, `IsProperExtendedRealFunction` from
Definition 2.5, `is_convex_function` from Definition 2.6, `intrinsicInterior ℝ` from Definition
3.7, and the Chapter 4 dual objects `conjugate_function`, `fenchel_dual_objective`, and
`fenchel_dual_problem_value` from Definitions 4.1 and 4.8. This file therefore keeps only the
duality and attainment statements, reusing those owners directly instead of repeating parallel
local copies. -/

private noncomputable def source0_zeroCaseValue
    (f g : E → EReal) : E → EReal :=
  fun d ↦ sInf (Set.range fun u : E ↦ f u + g (u + d))

/- Helper for Theorem 4.6: any feasible pair `(u, u + d)` puts `d` in the effective domain of the
perturbation value function. -/
end
