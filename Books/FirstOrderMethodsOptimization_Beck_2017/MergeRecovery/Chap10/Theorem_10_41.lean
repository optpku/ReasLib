import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_13
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Assumption_10_31
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_21
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_16
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_21
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_34
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_41
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap05.Theorem_5_25
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap10.Algorithm_10_6
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ}
variable {Lf σ : PosReal}
variable {xStar zMinusOne : E} {N : ℕ+} {R : ℝ}

section Problem

variable [hproblem : IsFastProximalGradientProblem f g XStar FOpt (PosReal.toNNReal Lf)]

/- Helper for Theorem 10.41: explicit owner spelling of the restarted FISTA outer sequence. -/
private abbrev source0_restartedZ : ℕ → E :=
  letI : IsProperExtendedRealFunction g := hproblem.g_proper
  letI : Fact (LowerSemicontinuous g) := ⟨hproblem.g_closed⟩
  letI : Fact (is_convex_function g) := ⟨hproblem.g_convex⟩
  restarted_fista f g Lf zMinusOne N

/- Helper for Theorem 10.41: after the initial prox step, the constant-stepsize FISTA iterate
owner from Algorithm 10.13 agrees with the generic FISTA iterate owner from Algorithm 10.6 under
the constant schedule `fun _ ↦ Lf`, shifted by one index because Algorithm 10.13 starts from
`x⁰ = T[Lf; f, g] z` while Algorithm 10.6 starts from `x⁰ = z`. -/
end Problem

end
