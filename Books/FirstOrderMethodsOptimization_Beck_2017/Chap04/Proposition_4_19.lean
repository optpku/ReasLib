module

public import ReasLib.Analysis.Convex.UnitBallBarrier

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

/- Proposition 4.19: the extended-real negative square-root barrier on the closed unit ball. -/
#check (negative_sqrt_one_sub_norm_sq_extension : E → EReal)

/- Proposition 4.19: the defining conditional formula, including the boundary of the ball. -/
#check (negative_sqrt_one_sub_norm_sq_extension_apply :
    ∀ (x : E), negative_sqrt_one_sub_norm_sq_extension x =
      if ‖x‖ ≤ 1 then ((-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) else ⊤)

/- Proposition 4.19: evaluation on the closed unit ball. -/
#check (negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one :
    ∀ {x : E}, ‖x‖ ≤ 1 → negative_sqrt_one_sub_norm_sq_extension x =
      ((-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal))

/- Proposition 4.19: evaluation outside the closed unit ball. -/
#check (negative_sqrt_one_sub_norm_sq_extension_of_one_lt_norm :
    ∀ {x : E}, 1 < ‖x‖ → negative_sqrt_one_sub_norm_sq_extension x = ⊤)

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Proposition 4.19: the finite Fenchel objective on the closed unit ball. -/
#check (conjugateObjective_onClosedUnitBall :
    ∀ (y : Module.Dual ℝ E) {x : E}, ‖x‖ ≤ 1 →
      ((y x : EReal) - negative_sqrt_one_sub_norm_sq_extension x) =
        (((y x + Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) : ℝ) : EReal))

end

/- Proposition 4.19: the scalar objective is bounded on the unit interval. -/
#check (scalarBarrierObjective_le :
    ∀ (d α : ℝ), 0 ≤ d → 0 ≤ α → α ≤ 1 →
      α * d + Real.sqrt (1 - α ^ (2 : ℕ)) ≤ Real.sqrt (d ^ (2 : ℕ) + 1))

/- Proposition 4.19: the explicit scalar optimizer attains the bound. -/
#check (scalarBarrierObjective_eq_optimizer :
    ∀ (d : ℝ), (d / Real.sqrt (d ^ (2 : ℕ) + 1)) * d +
        Real.sqrt (1 - (d / Real.sqrt (d ^ (2 : ℕ) + 1)) ^ (2 : ℕ)) =
      Real.sqrt (d ^ (2 : ℕ) + 1))

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Proposition 4.19: a functional with positive dual norm has a unit maximizing vector. -/
#check (exists_unitDualNormWitnessOfPos :
    ∀ (y : Module.Dual ℝ E), 0 < dualNorm y → ∃ u : E, ‖u‖ = 1 ∧ y u = dualNorm y)

/- Proposition 4.19: the unit-ball objective attains its upper bound. -/
#check (unitBallBarrierAttainsTargetValue :
    ∀ (y : Module.Dual ℝ E), ∃ x : E, ‖x‖ ≤ 1 ∧
      (((y x + Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) : ℝ) : EReal) =
        ((Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) : ℝ) : EReal))

/- Proposition 4.19: the Fenchel conjugate of the negative square-root unit-ball barrier is
`√(‖y‖_*² + 1)` on the algebraic dual of a finite-dimensional real normed space. -/
#check (negative_sqrt_one_sub_norm_sq_extension_conjugate_eq :
    ∀ (y : Module.Dual ℝ E),
      conjugate_function negative_sqrt_one_sub_norm_sq_extension y =
        ((Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) : ℝ) : EReal))

@[deprecated negative_sqrt_one_sub_norm_sq_extension_conjugate_eq (since := "2026-10-17")]
alias conjugate_negative_sqrt_one_sub_norm_sq_extension_eq_sqrt_dualNorm_sq_add_one :=
  negative_sqrt_one_sub_norm_sq_extension_conjugate_eq

end
