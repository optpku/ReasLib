module

public import FirstOrderMethodsOptimization_Beck_2017.Chap01.Lemma_1_1
public import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_42
public import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
public import ReasLib.Analysis.Convex.Conjugate.Quadratic

@[expose] public section

universe u

/- Helper for Proposition 4.22: each Fenchel objective value for
`x ↦ (1 / 2) * ‖x‖²` is bounded above by `(1 / 2) * ‖y‖_*²`. -/
#check (quadraticFenchelObjective_le_halfDualNormSq :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (y : Module.Dual ℝ E) (x : E),
    ((y x : EReal) - ((((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)) ≤
      ((((1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ)) : ℝ) : EReal))

/- Helper for Proposition 4.22: a positive dual norm is attained by a unit vector. -/
#check (exists_unitDualNormWitnessOfPos :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (y : Module.Dual ℝ E) (hy : 0 < dualNorm y),
    ∃ u : E, ‖u‖ = 1 ∧ y u = dualNorm y)

/-- A positive dual norm is attained by a unit vector. -/
lemma existsUnitDualNormWitnessOfPos
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (y : Module.Dual ℝ E) (hy : 0 < dualNorm y) :
    ∃ u : E, ‖u‖ = 1 ∧ y u = dualNorm y := by
  exact exists_unitDualNormWitnessOfPos y hy

/- Helper for Proposition 4.22: the scaled unit witness `dualNorm y • u` attains the value
`(1 / 2) * ‖y‖_*²` when `u` realizes the dual norm on the unit sphere. -/
#check (quadraticFenchelObjective_eq_halfDualNormSq_atScaledWitness :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (y : Module.Dual ℝ E) {u : E} (hu_norm : ‖u‖ = 1) (hu_dual : y u = dualNorm y),
    ((y (dualNorm y • u) : EReal) -
        ((((1 / 2 : ℝ) * ‖dualNorm y • u‖ ^ (2 : ℕ)) : ℝ) : EReal)) =
      ((((1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ)) : ℝ) : EReal))

/- Proposition 4.22 (`prop:4.22`): for `f(x) = (1 / 2) * ‖x‖ ^ 2`, the Fenchel conjugate
`f*` is `y ↦ (1 / 2) * ‖y‖_* ^ 2`. -/
#check (half_squared_norm_conjugate_eq_half_dualNorm_sq :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (y : Module.Dual ℝ E),
    conjugate_function (fun x : E ↦ ((((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)) y =
      ((((1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ)) : ℝ) : EReal))

/- Primal-space companion to Proposition 4.22: on a finite-dimensional real inner product space,
the Fenchel conjugate of `x ↦ (1 / 2) * ‖x‖ ^ 2`, viewed through `toDualMap ℝ E`, is again
`x ↦ (1 / 2) * ‖x‖ ^ 2`. -/
#check (conjugate_function_primal_half_squared_norm_eq_half_norm_sq :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (x : E),
    ((fun z : E ↦ ((((1 / 2 : ℝ) * ‖z‖ ^ (2 : ℕ)) : ℝ) : EReal))∗) x =
      ((((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal))
