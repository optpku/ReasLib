import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_21
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_33
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_16
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_21
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_41.FistaRateSupport
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap10.Algorithm_10_6
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

open scoped Gradient

section ObjectiveBridge

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf]

/- Helper for Theorem 10.41: on `effective_domain g`, the composite objective is the finite real
sum `f + g`. -/
end ObjectiveBridge

section FistaRate

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf]
variable (x0 : E) (L : ℕ → PosReal) {α : ℝ} {xStar : E}

/- Helper for Theorem 10.41: explicit-owner spelling of the generic FISTA iterate sequence. -/
private abbrev source0_fistaX
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf)
    (x0 : E) (L : ℕ → PosReal) : ℕ → E :=
  @fista_x E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L

/- Helper for Theorem 10.41: explicit-owner spelling of the generic FISTA momentum sequence. -/
private abbrev source0_fistaT
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf)
    (x0 : E) (L : ℕ → PosReal) : ℕ → ℝ :=
  @fista_t E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L

/- Helper for Theorem 10.41: explicit-owner spelling of the generic FISTA extrapolated sequence.
-/
private abbrev source0_fistaY
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf)
    (x0 : E) (L : ℕ → PosReal) : ℕ → E :=
  @fista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L

/- Helper for Theorem 10.41: the generic FISTA Lyapunov residual
`u^0 = x^0 - xStar` and
`u^(k+1) = t_k x^(k+1) - (xStar + (t_k - 1) x^k)`. -/
end FistaRate
