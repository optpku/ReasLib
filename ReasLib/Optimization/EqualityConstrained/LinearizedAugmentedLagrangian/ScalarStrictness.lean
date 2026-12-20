/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.ScalarCoordinate
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.ParameterRegion
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict inclusion of LALM parameter regions

Two globally regular scalar problems exhibit strict inclusion of the base
parameter region in the region for LALM with a second-order correction.
The zero objective with the identity constraint separates the regions
before initialization. With objective `sin x` and constraint
`2 * x - cos x`, the unique feasible starting point and a multiplier of
norm four give an initialized example. At proximal parameter 50 and
penalty 2200, the base region is empty and the corrected region contains
the pair with step radius `1 / 20` and multiplier bound 4.
-/

public section

open scoped ContDiff Gradient NNReal
open InnerProductSpace EuclideanSpace.Scalar

namespace LALM.Correction.ScalarStrictness

/-- The scalar constraint expression `r ↦ 2r - cos r`. -/
@[expose] noncomputable def scalarConstraint (r : ℝ) : ℝ :=
  2 * r - Real.cos r

/-- The objective on the scalar Euclidean space is the sine of its coordinate. -/
@[expose] noncomputable def objective (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sin (coordinate x)

/-- The constraint lifts the scalar value `2r - cos r` along the unit coordinate vector. -/
@[expose] noncomputable def constraint (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  scalarConstraint (coordinate x) • unitVector

/-- The objective has gradient `cos x` times the unit coordinate vector. -/
theorem hasGradientAt_objective (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt objective (Real.cos (coordinate x) • unitVector) x := by
  have hsin : HasGradientAt Real.sin (Real.cos (coordinate x)) (coordinate x) :=
    (Real.hasDerivAt_sin (coordinate x)).hasGradientAt'
  have hcomposed := hsin.hasFDerivAt.comp x coordinate.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  rw [toDual_smul_unitVector]
  convert hcomposed using 1
  all_goals rfl

/-- The objective gradient is the cosine of the coordinate times the unit vector. -/
theorem gradient_objective (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ objective x = Real.cos (coordinate x) • unitVector :=
  (hasGradientAt_objective x).gradient

/-- The derivative of `r ↦ 2r - cos r` is `2 + sin r`. -/
theorem hasDerivAt_scalarConstraint (r : ℝ) :
    HasDerivAt scalarConstraint (2 + Real.sin r) r := by
  change HasDerivAt ((fun x : ℝ => 2 * x) - Real.cos) (2 + Real.sin r) r
  simpa only [sub_neg_eq_add] using
    (hasDerivAt_const_mul (x := r) (2 : ℝ)).sub (Real.hasDerivAt_cos r)

/-- The constraint derivative is scalar multiplication by `2 + sin x`. -/
theorem hasFDerivAt_constraint (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt constraint
      ((2 + Real.sin (equiv x)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
  have hscalar :=
    (hasDerivAt_scalarConstraint (coordinate x)).hasFDerivAt.comp x coordinate.hasFDerivAt
  have hlift := hscalar.smul_const unitVector
  refine hlift.congr_fderiv ?_
  rw [coordinate_eq_equiv]
  exact scalarLift_comp_coordinate _

/-- The Fréchet derivative of the constraint is multiplication by `2 + sin x`
in scalar coordinates. -/
theorem fderiv_constraint (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ constraint x =
      (2 + Real.sin (equiv x)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (hasFDerivAt_constraint x).fderiv

/-- The constraint gradient is scalar multiplication by `2 + sin x`. -/
theorem constraintGradient_eq (x : EuclideanSpace ℝ (Fin 1)) :
    EqualityConstrained.constraintGradient constraint x =
      (2 + Real.sin (equiv x)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [EqualityConstrained.constraintGradient_def, fderiv_constraint]
  simp [ContinuousLinearMap.adjoint_id]

/-- The objective is smooth on the whole scalar Euclidean space. -/
theorem contDiff_objective : ContDiff ℝ ∞ objective := by
  have hcoordinate : ContDiff ℝ ∞ (fun x => coordinate x) := coordinate.contDiff
  convert hcoordinate.sin using 1
  all_goals rfl

/-- The constraint is smooth on the whole scalar Euclidean space. -/
theorem contDiff_constraint : ContDiff ℝ ∞ constraint := by
  have hcoordinate : ContDiff ℝ ∞ (fun x => coordinate x) := coordinate.contDiff
  have hscalar := (hcoordinate.const_smul (2 : ℝ)).sub hcoordinate.cos
  have hlift := hscalar.smul_const unitVector
  convert hlift using 1
  funext x
  simp [constraint, scalarConstraint]

/-- The objective is differentiable at every point of the scalar Euclidean space. -/
theorem differentiableOn_objective : DifferentiableOn ℝ objective Set.univ := by
  apply Differentiable.differentiableOn
  apply contDiff_objective.differentiable
  simp

/-- The constraint is differentiable at every point of the scalar Euclidean space. -/
theorem differentiableOn_constraint : DifferentiableOn ℝ constraint Set.univ := by
  apply Differentiable.differentiableOn
  apply contDiff_constraint.differentiable
  simp

/-- The objective is globally bounded below by `-1`. -/
theorem objective_lower_bound (x : EuclideanSpace ℝ (Fin 1)) :
    -1 ≤ objective x := by
  exact Real.neg_one_le_sin (coordinate x)

/-- The norm of the objective gradient is at most one. -/
theorem norm_gradient_objective_le_one (x : EuclideanSpace ℝ (Fin 1)) :
    ‖∇ objective x‖ ≤ 1 := by
  rw [gradient_objective, norm_smul, norm_unitVector, mul_one, Real.norm_eq_abs]
  exact Real.abs_cos_le_one (coordinate x)

/-- The objective gradient is globally one-Lipschitz. -/
theorem lipschitz_gradient_objective : LipschitzWith 1 (∇ objective) := by
  apply LipschitzWith.mk_one
  intro x y
  rw [gradient_objective, gradient_objective, dist_eq_norm, ← sub_smul, norm_smul,
    norm_unitVector, mul_one, Real.norm_eq_abs]
  calc
    |Real.cos (coordinate x) - Real.cos (coordinate y)| ≤
        |coordinate x - coordinate y| :=
      Real.abs_cos_sub_cos_le (coordinate x) (coordinate y)
    _ = dist (coordinate x) (coordinate y) := (Real.dist_eq _ _).symm
    _ = dist x y := dist_coordinate x y

/-- The constraint-gradient operator has norm at most three. -/
theorem norm_constraintGradient_le_three (x : EuclideanSpace ℝ (Fin 1)) :
    ‖EqualityConstrained.constraintGradient constraint x‖ ≤ 3 := by
  have hsinLower := Real.neg_one_le_sin (equiv x)
  have hsinUpper := Real.sin_le_one (equiv x)
  have hcoefficientNonneg : 0 ≤ 2 + Real.sin (equiv x) := by linarith
  rw [constraintGradient_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hcoefficientNonneg]
  simp only [ContinuousLinearMap.norm_id, mul_one]
  linarith

/-- The constraint-gradient operator is globally one-Lipschitz. -/
theorem lipschitz_constraintGradient :
    LipschitzWith 1 (EqualityConstrained.constraintGradient constraint) := by
  apply LipschitzWith.mk_one
  intro x y
  rw [constraintGradient_eq, constraintGradient_eq, dist_eq_norm,
    ← sub_smul (2 + Real.sin (equiv x)) (2 + Real.sin (equiv y))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))),
    norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
  have htrig := Real.abs_sin_sub_sin_le (equiv x) (equiv y)
  have hdistance : |equiv x - equiv y| = dist x y := by
    rw [← Real.dist_eq, dist_equiv]
  rw [hdistance] at htrig
  convert htrig using 1
  all_goals ring_nf

/-- The constraint-gradient operator has global lower modulus one. -/
theorem constraintGradient_lower_bound (x u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ ≤ ‖EqualityConstrained.constraintGradient constraint x u‖ := by
  have hsinLower := Real.neg_one_le_sin (equiv x)
  have hcoefficientNonneg : 0 ≤ 2 + Real.sin (equiv x) := by linarith
  rw [constraintGradient_eq, smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hcoefficientNonneg, ContinuousLinearMap.id_apply]
  nlinarith [norm_nonneg u]

/-- The sine objective and lifted constraint satisfy global equality-constrained
regularity with `G = L_f = L_c = σ = 1`, `M = 3`, and objective lower bound `-1`. -/
@[expose] noncomputable def regularity : EqualityConstrained.Regularity objective constraint :=
  { region := Set.univ
    objectiveLower := -1
    gradientBound := 1
    gradientLipschitz := 1
    constraintGradientBound := 3
    constraintGradientLipschitz := 1
    licqModulus := 1
    nonempty_region := Set.univ_nonempty
    isOpen_region := isOpen_univ
    gradientBound_pos := zero_lt_one
    gradientLipschitz_pos := zero_lt_one
    constraintGradientBound_pos := by norm_num
    constraintGradientLipschitz_pos := zero_lt_one
    differentiableOn_objective := differentiableOn_objective
    differentiableOn_constraint := differentiableOn_constraint
    objectiveLower_le := fun x _ => objective_lower_bound x
    norm_gradient_le := fun x _ => norm_gradient_objective_le_one x
    lipschitzOn_gradient := lipschitz_gradient_objective.lipschitzOnWith
    norm_constraintGradient_le := fun x _ => norm_constraintGradient_le_three x
    lipschitzOn_constraintGradient := lipschitz_constraintGradient.lipschitzOnWith
    licqLowerBound := fun x _ u => by
      simpa using constraintGradient_lower_bound x u }

/-- The regularity region is all of the scalar Euclidean space. -/
theorem regularity_region : regularity.region = Set.univ := by
  rfl

/-- The objective lower bound is `-1` and the constraint-gradient norm bound is `3`.
The gradient bound, both Lipschitz constants, and the LICQ modulus are all `1`. -/
theorem regularity_constants :
    regularity.objectiveLower = -1 ∧ regularity.gradientBound = 1 ∧
      regularity.gradientLipschitz = 1 ∧ regularity.constraintGradientBound = 3 ∧
      regularity.constraintGradientLipschitz = 1 ∧ regularity.licqModulus = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The scalar constraint is continuous. -/
theorem continuous_scalarConstraint : Continuous scalarConstraint := by
  rw [continuous_iff_continuousAt]
  intro r
  exact (hasDerivAt_scalarConstraint r).continuousAt

/-- The scalar constraint `r ↦ 2r - cos r` is strictly increasing. -/
theorem strictMono_scalarConstraint : StrictMono scalarConstraint := by
  intro x y hxy
  have hcos := Real.abs_cos_sub_cos_le y x
  have hcosUpper : Real.cos y - Real.cos x ≤ y - x := by
    calc
      Real.cos y - Real.cos x ≤ |Real.cos y - Real.cos x| := le_abs_self _
      _ ≤ |y - x| := hcos
      _ = y - x := abs_of_pos (sub_pos.mpr hxy)
  simp only [scalarConstraint]
  linarith

/-- The scalar constraint is nonpositive at zero. -/
theorem scalarConstraint_zero_nonpos : scalarConstraint 0 ≤ 0 := by
  norm_num [scalarConstraint]

/-- The scalar constraint is nonnegative at one half. -/
theorem scalarConstraint_half_nonneg : 0 ≤ scalarConstraint (1 / 2) := by
  have hcos := Real.cos_le_one (1 / 2)
  simp only [scalarConstraint]
  norm_num at hcos ⊢
  linarith

/-- The scalar constraint has a zero. -/
theorem exists_scalarRoot : ∃ r : ℝ, scalarConstraint r = 0 := by
  have hzeroInRange : 0 ∈ Set.range scalarConstraint :=
    mem_range_of_exists_le_of_exists_ge continuous_scalarConstraint
      ⟨0, scalarConstraint_zero_nonpos⟩ ⟨1 / 2, scalarConstraint_half_nonneg⟩
  exact hzeroInRange

/-- The scalar constraint has a unique zero. -/
theorem existsUnique_scalarRoot : ∃! r : ℝ, scalarConstraint r = 0 := by
  obtain ⟨r, hr⟩ := exists_scalarRoot
  refine ⟨r, hr, ?_⟩
  intro y hy
  exact strictMono_scalarConstraint.injective (hy.trans hr.symm)

/-- The unique scalar root used for the initialization. -/
@[expose] noncomputable def scalarRoot : ℝ :=
  Classical.choose exists_scalarRoot

/-- The chosen scalar root satisfies the scalar constraint. -/
theorem scalarConstraint_scalarRoot : scalarConstraint scalarRoot = 0 :=
  Classical.choose_spec exists_scalarRoot

/-- The initial point is the scalar root along the unit coordinate vector. -/
@[expose] noncomputable def initialPoint : EuclideanSpace ℝ (Fin 1) :=
  scalarRoot • unitVector

/-- The initial point has coordinate equal to the scalar root. -/
theorem coordinate_initialPoint : coordinate initialPoint = scalarRoot := by
  rw [coordinate_eq_equiv, initialPoint, map_smul]
  simp [unitVector]

/-- The initial point is feasible. -/
theorem constraint_initialPoint : constraint initialPoint = 0 := by
  rw [constraint, coordinate_initialPoint, scalarConstraint_scalarRoot, zero_smul]

/-- The lifted constraint has a unique feasible point in the scalar Euclidean space. -/
theorem existsUnique_constraintRoot : ∃! x : EuclideanSpace ℝ (Fin 1), constraint x = 0 := by
  refine ⟨initialPoint, constraint_initialPoint, ?_⟩
  intro x hx
  have hscalar : scalarConstraint (coordinate x) = 0 := by
    have himage := congrArg (fun z => equiv z) hx
    simpa [constraint, unitVector] using himage
  have hcoordinate : coordinate x = scalarRoot :=
    strictMono_scalarConstraint.injective
      (hscalar.trans scalarConstraint_scalarRoot.symm)
  rw [← coordinate_smul_unitVector x, hcoordinate, initialPoint]

/-- The initial multiplier is `4` times the unit coordinate vector. -/
@[expose] noncomputable def initialMultiplier : EuclideanSpace ℝ (Fin 1) :=
  (4 : ℝ) • unitVector

/-- The initial multiplier has norm exactly four. -/
theorem norm_initialMultiplier : ‖initialMultiplier‖ = 4 := by
  rw [initialMultiplier, norm_smul, norm_unitVector, mul_one]
  norm_num

/-- The corrected step radius `Δ = 1 / 20`. -/
@[expose] noncomputable def delta : NNRealˣ :=
  Units.mk0 (1 / 20 : ℝ≥0) (by norm_num)

/-- The proximal parameter `β = 50`. -/
@[expose] noncomputable def beta : NNRealˣ :=
  Units.mk0 (50 : ℝ≥0) (by norm_num)

/-- The penalty parameter `ρ = 2200`. -/
@[expose] noncomputable def rho : NNRealˣ :=
  Units.mk0 (2200 : ℝ≥0) (by norm_num)

/-- The multiplier bound `Λ = 4`. -/
@[expose] noncomputable def multiplierBound : NNRealˣ :=
  Units.mk0 (4 : ℝ≥0) (by norm_num)

/-- The real value of the corrected step radius is `1 / 20`. -/
theorem delta_eq : (delta : ℝ) = 1 / 20 := by
  norm_num [delta]

/-- The real value of the proximal parameter is `50`. -/
theorem beta_eq : (beta : ℝ) = 50 := by
  norm_num [beta]

/-- The real value of the penalty parameter is `2200`. -/
theorem rho_eq : (rho : ℝ) = 2200 := by
  norm_num [rho]

/-- The real value of the multiplier bound is `4`. -/
theorem multiplierBound_eq : (multiplierBound : ℝ) = 4 := by
  norm_num [multiplierBound]

/-- The correction step constant is `1 / 2`. -/
theorem stepConstant_eq : stepConstant regularity = 1 / 2 := by
  rw [stepConstant_def]
  norm_num [regularity]

/-- The correction error constant is `1 / 8`. -/
theorem errorConstant_eq : errorConstant regularity = 1 / 8 := by
  rw [errorConstant_def]
  norm_num [regularity]

/-- The corrected-error factor is `1 / 3200`. -/
theorem errorFactor_eq : errorFactor regularity delta = 1 / 3200 := by
  rw [errorFactor_def, errorConstant_eq, delta_eq]
  norm_num

/-- The displacement factor is `41 / 40`. -/
theorem displacementFactor_eq :
    displacementFactor regularity delta = 41 / 40 := by
  rw [displacementFactor_def, stepConstant_eq, delta_eq]
  norm_num

/-- The corrected primal constant is `16033 / 320`. -/
theorem primalConstant_eq :
    primalConstant regularity delta beta rho = 16033 / 320 := by
  rw [primalConstant_def, errorFactor_eq, delta_eq, beta_eq,
    rho_eq]
  norm_num [regularity]

/-- The corrected primal comparison constant is `17673 / 320`. -/
theorem primalComparisonConstant_eq :
    primalComparisonConstant regularity delta beta rho
      multiplierBound = 17673 / 320 := by
  rw [primalComparisonConstant_def, primalConstant_eq,
    displacementFactor_eq, multiplierBound_eq]
  norm_num [regularity]

/-- The corrected multiplier-radius expression is strictly below four. -/
theorem parameterBound_lt :
    ((regularity.gradientBound + beta * delta +
      rho * regularity.constraintGradientBound *
        errorFactor regularity delta * delta ^ 2) /
        regularity.licqModulus : ℝ) < multiplierBound := by
  rw [errorFactor_eq, delta_eq, beta_eq, rho_eq,
    multiplierBound_eq]
  norm_num [regularity]

/-- The corrected comparison expression is strictly below `1 / 20`. -/
theorem comparisonBound_lt :
    (regularity.gradientBound / beta +
      3 * regularity.constraintGradientBound * multiplierBound /
        (beta + rho * regularity.licqModulus ^ 2) : ℝ) < delta := by
  rw [delta_eq, beta_eq, rho_eq, multiplierBound_eq]
  norm_num [regularity]

/-- The corrected model constant is strictly below `6 / 5`. -/
theorem modelConstant_lt :
    modelConstant regularity delta rho multiplierBound < 6 / 5 := by
  rw [modelConstant_def, stepConstant_eq, errorFactor_eq,
    displacementFactor_eq, delta_eq, rho_eq,
    multiplierBound_eq]
  norm_num [regularity]

/-- The corrected multiplier-primal expression is strictly below `2008`. -/
theorem multiplierPrimalExpression_lt :
    8 * multiplierPrimalConstant regularity delta beta rho
      multiplierBound / beta < 2008 := by
  rw [multiplierPrimalConstant_def, primalConstant_eq,
    primalComparisonConstant_eq, beta_eq]
  have hmax : ((16033 : ℝ) / 320) ^ 2 ≤ ((17673 : ℝ) / 320) ^ 2 := by
    norm_num
  rw [max_eq_right hmax]
  norm_num [regularity]

/-- The multiplier bound dominates the corrected multiplier-radius expression
at the fixed parameter values. -/
theorem parameterBound_le :
    ((regularity.gradientBound + beta * delta +
      rho * regularity.constraintGradientBound *
        errorFactor regularity delta * delta ^ 2) /
        regularity.licqModulus : ℝ) ≤ multiplierBound :=
  parameterBound_lt.le

/-- The corrected comparison expression is at most the fixed step radius. -/
theorem comparisonBound_le :
    (regularity.gradientBound / beta +
      3 * regularity.constraintGradientBound * multiplierBound /
        (beta + rho * regularity.licqModulus ^ 2) : ℝ) ≤ delta :=
  comparisonBound_lt.le

/-- The corrected model constant is at most three eighths of `β`. -/
theorem modelConstant_le :
    modelConstant regularity delta rho multiplierBound ≤
      3 * beta / 8 := by
  have hthreshold : (6 : ℝ) / 5 ≤ 3 * beta / 8 := by
    rw [beta_eq]
    norm_num
  exact (lt_of_lt_of_le modelConstant_lt hthreshold).le

/-- The corrected penalty dominates the multiplier-primal expression. -/
theorem multiplierPrimalExpression_le :
    8 * multiplierPrimalConstant regularity delta beta rho
      multiplierBound / beta ≤ rho := by
  have hthreshold : (2008 : ℝ) ≤ rho := by
    rw [rho_eq]
    norm_num
  exact (lt_of_lt_of_le multiplierPrimalExpression_lt hthreshold).le

/-- The radius `1 / 20`, proximal parameter `50`, penalty `2200`, and
multiplier bound `4` satisfy the corrected admissibility inequalities. -/
@[expose] noncomputable def correctedAdmissibleParameters : AdmissibleParameters regularity :=
  { delta := delta
    beta := beta
    rho := rho
    multiplierBound := multiplierBound
    parameterBound_le := parameterBound_le
    comparisonBound_le := comparisonBound_le
    modelConstant_le := modelConstant_le
    multiplierPrimalConstant_le := multiplierPrimalExpression_le }

/-- The multiplier initialization obeys `Λ = 4`. -/
theorem initialMultiplierBound :
    ‖initialMultiplier‖ ≤ (correctedAdmissibleParameters.multiplierBound : ℝ) := by
  rw [norm_initialMultiplier]
  norm_num [correctedAdmissibleParameters, multiplierBound]

/-- Feasibility of the unique root makes the initial residual vanish. -/
theorem initialResidualBound :
    (correctedAdmissibleParameters.rho : ℝ) * ‖constraint initialPoint‖ ≤
      correctedAdmissibleParameters.multiplierBound := by
  rw [constraint_initialPoint, norm_zero, mul_zero]
  positivity

/-- The corrected parameters `(1 / 20, 50, 2200, 4)` satisfy the initialization
bounds at the unique feasible point with initial multiplier of norm four. -/
@[expose] noncomputable def correctedParameters :
    Parameters regularity initialPoint initialMultiplier :=
  { toAdmissibleParameters := correctedAdmissibleParameters
    norm_multiplier₀_le := initialMultiplierBound
    initialResidual_le := initialResidualBound }

/-- The corrected initialized certificate has the exact four coordinates. -/
theorem correctedParameters_coordinates :
    correctedParameters.delta = delta ∧
      correctedParameters.beta = beta ∧
      correctedParameters.rho = rho ∧
      correctedParameters.multiplierBound = multiplierBound := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The sine objective and lifted trigonometric constraint have global regularity
and a unique feasible starting point. The initial multiplier has norm four and the
corrected certificate has radius `1 / 20`, proximal parameter `50`, penalty `2200`,
and multiplier bound `4`. -/
theorem witness_spec :
    regularity.region = Set.univ ∧
      (∃! x : EuclideanSpace ℝ (Fin 1), constraint x = 0) ∧
      constraint initialPoint = 0 ∧ ‖initialMultiplier‖ = 4 ∧
      (correctedParameters.delta : ℝ) = 1 / 20 ∧
      (correctedParameters.beta : ℝ) = 50 ∧
      (correctedParameters.rho : ℝ) = 2200 ∧
      (correctedParameters.multiplierBound : ℝ) = 4 := by
  refine ⟨regularity_region, existsUnique_constraintRoot, constraint_initialPoint,
    norm_initialMultiplier, ?_⟩
  exact ⟨delta_eq, beta_eq, rho_eq, multiplierBound_eq⟩

/-- Every base certificate for the fixed initialization has multiplier bound at least four. -/
private lemma baseMultiplierBound_ge_four
    (base : _root_.LALM.Parameters regularity initialPoint initialMultiplier) :
    (4 : ℝ) ≤ base.multiplierBound := by
  rw [← norm_initialMultiplier]
  exact base.norm_multiplier₀_le

/-- Any base certificate at `β = 50` and `ρ = 2200` would have
`Δ_base ≥ 9 / 250`. -/
private lemma baseDelta_ge_nine_div_twoFifty
    (base : _root_.LALM.Parameters regularity initialPoint initialMultiplier)
    (hbeta : base.beta = beta) (hrho : base.rho = rho) :
    (9 : ℝ) / 250 ≤ base.delta := by
  have hcomparison := base.comparisonBound_le
  have hmultiplier := baseMultiplierBound_ge_four base
  have hbetaReal : (base.beta : ℝ) = 50 := by rw [hbeta, beta_eq]
  have hrhoReal : (base.rho : ℝ) = 2200 := by rw [hrho, rho_eq]
  rw [hbetaReal, hrhoReal] at hcomparison
  norm_num [regularity] at hcomparison
  nlinarith

/-- No base initialized certificate exists at the fixed scalar values
`β = 50` and `ρ = 2200`. -/
theorem noBaseParameters
    (base : _root_.LALM.Parameters regularity initialPoint initialMultiplier)
    (hbeta : base.beta = beta) (hrho : base.rho = rho) : False := by
  have hdelta := baseDelta_ge_nine_div_twoFifty base hbeta hrho
  have hbetaReal : (base.beta : ℝ) = 50 := by rw [hbeta, beta_eq]
  have hrhoReal : (base.rho : ℝ) = 2200 := by rw [hrho, rho_eq]
  have hprimal :
      _root_.LALM.primalConstant regularity base.delta base.beta base.rho =
        50 + 3300 * (base.delta : ℝ) := by
    rw [_root_.LALM.primalConstant_def, hbetaReal, hrhoReal,
      LALM.linearizationConstant_def]
    norm_num [regularity]
  have hmaxLower :
      (50 + 3300 * (base.delta : ℝ)) ^ 2 ≤
        max ((_root_.LALM.primalConstant regularity base.delta base.beta base.rho) ^ 2)
          ((_root_.LALM.primalComparisonConstant regularity base.delta base.beta base.rho
            base.multiplierBound) ^ 2) := by
    rw [hprimal]
    exact le_max_left _ _
  rw [hbetaReal, hrhoReal] at hmaxLower
  have hpenalty := base.multiplierPrimalConstant_le
  rw [_root_.LALM.multiplierPrimalConstant_def, hbetaReal, hrhoReal] at hpenalty
  have hlicqReal : (regularity.licqModulus : ℝ) = 1 := rfl
  rw [hlicqReal] at hpenalty
  norm_num at hpenalty
  have hlower : (50 : ℝ) + 3300 * (9 / 250) ≤ 50 + 3300 * (base.delta : ℝ) := by
    linarith
  have hnonneg : (0 : ℝ) ≤ 50 + 3300 * (9 / 250) := by norm_num
  have hsquare := pow_le_pow_left₀ hnonneg hlower 2
  nlinarith only [hmaxLower, hpenalty, hsquare]

end LALM.Correction.ScalarStrictness

namespace LALM.Correction

/-- The constraint gradient of the identity map is the
identity continuous linear map. -/
private lemma constraintGradient_id
    (x : EuclideanSpace ℝ (Fin 1)) :
    EqualityConstrained.constraintGradient
        (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  -- Reduce the constraint gradient to the adjoint of the derivative of `id`.
  rw [EqualityConstrained.constraintGradient_def, fderiv_id,
    ContinuousLinearMap.adjoint_id]

/-- The identity constraint gradient has operator norm
at most one at every point. -/
private lemma norm_constraintGradient_id_le_one
    (x : EuclideanSpace ℝ (Fin 1)) :
    ‖EqualityConstrained.constraintGradient
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ≤
        (1 : ℝ≥0) := by
  -- Rewrite to the identity continuous linear map and use its canonical norm bound.
  rw [constraintGradient_id]
  exact ContinuousLinearMap.norm_id_le

/-- The identity constraint gradient is one-Lipschitz
on every subset of the scalar Euclidean space. -/
private lemma constraintGradient_id_lipschitzOn
    (s : Set (EuclideanSpace ℝ (Fin 1))) :
    LipschitzOnWith (1 : ℝ≥0)
      (EqualityConstrained.constraintGradient
        (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))) s := by
  -- Both endpoint gradients are the same identity map, so their distance vanishes.
  intro x hx y hy
  rw [constraintGradient_id, constraintGradient_id]
  simp

/-- The zero objective and identity constraint admit
the fixed global regularity constants used in the strictness witness. -/
private lemma existsRegularityForZeroObjectiveIdentityConstraint :
    ∃ h : EqualityConstrained.Regularity
        (fun _ : EuclideanSpace ℝ (Fin 1) => 0)
        (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      h.region = Set.univ ∧
        h.gradientBound = 4 / 25 ∧
        h.gradientLipschitz = 1 / 100 ∧
        h.constraintGradientBound = 1 ∧
        h.constraintGradientLipschitz = 1 ∧
        h.licqModulus = 1 := by
  -- Establish each analytic field before assembling the regularity record.
  have objectiveLower_le :
      ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ Set.univ → (0 : ℝ) ≤ 0 := by
    intro x hx
    norm_num
  have norm_gradient_le :
      ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ Set.univ →
        ‖gradient (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ)) x‖ ≤
          (4 / 25 : ℝ≥0) := by
    intro x hx
    norm_num
  have lipschitzOn_gradient :
      LipschitzOnWith (1 / 100 : ℝ≥0)
        (gradient (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ))) Set.univ := by
    intro x hx y hy
    simp
  have differentiableOn_objective :
      DifferentiableOn ℝ (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ)) Set.univ := by
    apply Differentiable.differentiableOn
    exact differentiable_const 0
  have differentiableOn_constraint :
      DifferentiableOn ℝ
        (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) Set.univ := by
    apply Differentiable.differentiableOn
    exact differentiable_id
  have gradientBound_pos : (0 : ℝ≥0) < 4 / 25 := by
    norm_num
  have gradientLipschitz_pos : (0 : ℝ≥0) < 1 / 100 := by
    norm_num
  have constraintGradientBound_pos : (0 : ℝ≥0) < 1 := by
    norm_num
  have constraintGradientLipschitz_pos : (0 : ℝ≥0) < 1 := by
    norm_num
  have norm_constraintGradient_le :
      ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ Set.univ →
        ‖EqualityConstrained.constraintGradient
          (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ≤
            (1 : ℝ≥0) := by
    intro x hx
    exact norm_constraintGradient_id_le_one x
  have licqLowerBound :
      ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ Set.univ →
        ∀ u : EuclideanSpace ℝ (Fin 1),
          (1 : NNRealˣ) * ‖u‖ ≤
            ‖EqualityConstrained.constraintGradient
              (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x u‖ := by
    intro x hx u
    rw [constraintGradient_id]
    norm_num
  let h : EqualityConstrained.Regularity
      (fun _ : EuclideanSpace ℝ (Fin 1) => 0)
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :=
    { region := Set.univ
      objectiveLower := 0
      gradientBound := 4 / 25
      gradientLipschitz := 1 / 100
      constraintGradientBound := 1
      constraintGradientLipschitz := 1
      licqModulus := 1
      nonempty_region := Set.univ_nonempty
      isOpen_region := isOpen_univ
      gradientBound_pos
      gradientLipschitz_pos
      constraintGradientBound_pos
      constraintGradientLipschitz_pos
      differentiableOn_objective
      differentiableOn_constraint
      objectiveLower_le
      norm_gradient_le
      lipschitzOn_gradient
      norm_constraintGradient_le
      lipschitzOn_constraintGradient := constraintGradient_id_lipschitzOn Set.univ
      licqLowerBound }
  -- The constructor stores the six chosen constants without further transport.
  refine ⟨h, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The first two scalar base-parameter inequalities
with `β = 1` and `ρ = 128` are inconsistent. -/
private lemma baseFirstTwoParameterBoundsInconsistent
    (delta multiplierBound : ℝ)
    (parameterBound : 4 / 25 + delta + 64 * delta ^ 2 ≤ multiplierBound)
    (comparisonBound : 4 / 25 + 3 * multiplierBound / 129 ≤ delta) : False := by
  -- The discriminant obstruction is exposed by the square centered at `21 / 64`.
  nlinarith [sq_nonneg (64 * delta - 21)]

/-- The fixed scalar regularity constants make the base
parameter region empty at `β = 1` and `ρ = 128`. -/
private lemma baseParameterRegion_eq_empty_of_scalarIdentityBounds
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (h : EqualityConstrained.Regularity f c) (beta rho : NNRealˣ)
    (gradientBound_eq : h.gradientBound = 4 / 25)
    (constraintGradientBound_eq : h.constraintGradientBound = 1)
    (constraintGradientLipschitz_eq : h.constraintGradientLipschitz = 1)
    (licqModulus_eq : h.licqModulus = 1)
    (beta_eq : (beta : ℝ) = 1) (rho_eq : (rho : ℝ) = 128) :
    LALM.parameterRegion h beta rho = ∅ := by
  -- Expose a hypothetical base certificate and normalize only its first two bounds.
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro values values_mem
  rw [LALM.mem_parameterRegion] at values_mem
  obtain ⟨params, params_beta, params_rho, params_delta, params_multiplierBound⟩ :=
    values_mem
  have params_beta_eq : (params.beta : ℝ) = 1 := by
    rw [params_beta, beta_eq]
  have params_rho_eq : (params.rho : ℝ) = 128 := by
    rw [params_rho, rho_eq]
  have parameterBound :
      4 / 25 + (params.delta : ℝ) + 64 * (params.delta : ℝ) ^ 2 ≤
        (params.multiplierBound : ℝ) := by
    have parameterBound_le := params.parameterBound_le
    norm_num [LALM.linearizationConstant_def, gradientBound_eq,
      constraintGradientBound_eq, constraintGradientLipschitz_eq, licqModulus_eq,
      params_beta_eq, params_rho_eq] at parameterBound_le ⊢
    exact parameterBound_le
  have comparisonBound :
      4 / 25 + 3 * (params.multiplierBound : ℝ) / 129 ≤
        (params.delta : ℝ) := by
    have comparisonBound_le := params.comparisonBound_le
    norm_num [gradientBound_eq, constraintGradientBound_eq, licqModulus_eq,
      params_beta_eq, params_rho_eq] at comparisonBound_le ⊢
    exact comparisonBound_le
  -- The normalized pair is ruled out by the scalar polynomial obstruction.
  exact baseFirstTwoParameterBoundsInconsistent _ _ parameterBound comparisonBound

/-- The fixed scalar regularity constants admit the
corrected parameter pair `Δ = 1 / 4`, `Λ = 1 / 2` at `β = 1`, `ρ = 128`. -/
private lemma correctedParameterRegion_nonempty_of_scalarIdentityBounds
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (h : EqualityConstrained.Regularity f c)
    (gradientBound_eq : h.gradientBound = 4 / 25)
    (gradientLipschitz_eq : h.gradientLipschitz = 1 / 100)
    (constraintGradientBound_eq : h.constraintGradientBound = 1)
    (constraintGradientLipschitz_eq : h.constraintGradientLipschitz = 1)
    (licqModulus_eq : h.licqModulus = 1) :
    ∃ beta rho : NNRealˣ,
      (beta : ℝ) = 1 ∧ (rho : ℝ) = 128 ∧
        (parameterRegion h beta rho).Nonempty := by
  -- Build the three nontrivial positive unit values from named nonzero facts.
  have delta_ne : (1 / 4 : ℝ≥0) ≠ 0 := by
    norm_num
  have rho_ne : (128 : ℝ≥0) ≠ 0 := by
    norm_num
  have multiplierBound_ne : (1 / 2 : ℝ≥0) ≠ 0 := by
    norm_num
  let delta : NNRealˣ := Units.mk0 (1 / 4 : ℝ≥0) delta_ne
  let beta : NNRealˣ := 1
  let rho : NNRealˣ := Units.mk0 (128 : ℝ≥0) rho_ne
  let multiplierBound : NNRealˣ := Units.mk0 (1 / 2 : ℝ≥0) multiplierBound_ne
  have delta_eq : (delta : ℝ) = 1 / 4 := by
    simp [delta]
  have beta_eq : (beta : ℝ) = 1 := by
    norm_num [beta]
  have rho_eq : (rho : ℝ) = 128 := by
    simp [rho]
  have multiplierBound_eq : (multiplierBound : ℝ) = 1 / 2 := by
    simp [multiplierBound]
  -- Normalize each corrected constant once before using it in the four rational bounds.
  have stepConstant_eq : stepConstant h = 1 / 2 := by
    rw [stepConstant_def, constraintGradientLipschitz_eq, licqModulus_eq]
    norm_num
  have errorConstant_eq : errorConstant h = 1 / 8 := by
    rw [errorConstant_def, constraintGradientLipschitz_eq, licqModulus_eq]
    norm_num
  have errorFactor_eq : errorFactor h delta = 1 / 128 := by
    rw [errorFactor_def, errorConstant_eq, delta_eq]
    norm_num
  have displacementFactor_eq : displacementFactor h delta = 9 / 8 := by
    rw [displacementFactor_def, stepConstant_eq, delta_eq]
    norm_num
  have primalConstant_eq : primalConstant h delta beta rho = 5 / 4 := by
    rw [primalConstant_def, constraintGradientBound_eq, errorFactor_eq,
      delta_eq, beta_eq, rho_eq]
    norm_num
  have primalComparisonConstant_eq :
      primalComparisonConstant h delta beta rho multiplierBound = 1459 / 800 := by
    rw [primalComparisonConstant_def, primalConstant_eq, gradientLipschitz_eq,
      constraintGradientLipschitz_eq, multiplierBound_eq, displacementFactor_eq]
    norm_num
  have parameterBound_le :
      ((h.gradientBound + beta * delta +
        rho * h.constraintGradientBound * errorFactor h delta * delta ^ 2) /
          h.licqModulus : ℝ) ≤ multiplierBound := by
    rw [gradientBound_eq, constraintGradientBound_eq, licqModulus_eq, errorFactor_eq,
      delta_eq, beta_eq, rho_eq, multiplierBound_eq]
    norm_num
  have comparisonBound_le :
      (h.gradientBound / beta +
        3 * h.constraintGradientBound * multiplierBound /
          (beta + rho * h.licqModulus ^ 2) : ℝ) ≤ delta := by
    rw [gradientBound_eq, constraintGradientBound_eq, licqModulus_eq,
      delta_eq, beta_eq, rho_eq, multiplierBound_eq]
    norm_num
  have modelConstant_le :
      modelConstant h delta rho multiplierBound ≤ 3 * beta / 8 := by
    rw [modelConstant_def, gradientBound_eq, gradientLipschitz_eq,
      constraintGradientBound_eq, stepConstant_eq, errorFactor_eq, displacementFactor_eq,
      delta_eq, beta_eq, rho_eq, multiplierBound_eq]
    norm_num
  have max_branch : ((5 : ℝ) / 4) ^ 2 ≤ ((1459 : ℝ) / 800) ^ 2 := by
    norm_num
  have multiplierPrimalConstant_le :
      8 * multiplierPrimalConstant h delta beta rho multiplierBound / beta ≤ rho := by
    rw [multiplierPrimalConstant_def, licqModulus_eq, primalConstant_eq,
      primalComparisonConstant_eq, max_eq_right max_branch, beta_eq, rho_eq]
    norm_num
  let params : AdmissibleParameters h :=
    { delta
      beta
      rho
      multiplierBound
      parameterBound_le
      comparisonBound_le
      modelConstant_le
      multiplierPrimalConstant_le }
  -- The nonemptiness companion packages the certificate at its own varying coordinates.
  refine ⟨beta, rho, beta_eq, rho_eq, ?_⟩
  rw [parameterRegion_nonempty_iff]
  exact ⟨params, rfl, rfl⟩

/-- The auxiliary, initialization-independent sufficient regions can already be
strictly separated for a globally regular scalar problem. -/
theorem strictAuxiliaryParameterRegion :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : EqualityConstrained.Regularity f c)
      (beta rho : NNRealˣ),
      h.region = Set.univ ∧
        LALM.parameterRegion h beta rho = ∅ ∧
          (parameterRegion h beta rho).Nonempty := by
  -- Obtain the global scalar regularity witness and expose its fixed constants.
  obtain ⟨h, hregion, hgradientBound, hgradientLipschitz,
    hconstraintGradientBound, hconstraintGradientLipschitz, hlicqModulus⟩ :=
      existsRegularityForZeroObjectiveIdentityConstraint
  -- Use the explicit corrected certificate, then rule out every base pair at the same `β, ρ`.
  obtain ⟨beta, rho, beta_eq, rho_eq, corrected_nonempty⟩ :=
    correctedParameterRegion_nonempty_of_scalarIdentityBounds h hgradientBound
      hgradientLipschitz hconstraintGradientBound hconstraintGradientLipschitz
      hlicqModulus
  have base_empty :=
    baseParameterRegion_eq_empty_of_scalarIdentityBounds h beta rho hgradientBound
      hconstraintGradientBound hconstraintGradientLipschitz hlicqModulus beta_eq rho_eq
  -- Assemble the scalar problem and its strict region comparison.
  exact ⟨fun _ : EuclideanSpace ℝ (Fin 1) => 0, id, h, beta, rho,
    hregion, base_empty, corrected_nonempty⟩

/-- For the scalar problem `f(x) = sin x`, `c(x) = 2x - cos x`
with its unique feasible starting point, the initialized base region is empty
and the corrected region contains the prescribed pair at
`Δ = 1 / 20`, `Λ = 4`, `β = 50`, and `ρ = 2200`. -/
theorem sourceStrictParameterRegion :
    ScalarStrictness.regularity.region = Set.univ ∧
      (∃! x : EuclideanSpace ℝ (Fin 1), ScalarStrictness.constraint x = 0) ∧
      ScalarStrictness.constraint ScalarStrictness.initialPoint = 0 ∧
      ‖ScalarStrictness.initialMultiplier‖ = 4 ∧
      (ScalarStrictness.delta : ℝ) = 1 / 20 ∧
      (ScalarStrictness.beta : ℝ) = 50 ∧
      (ScalarStrictness.rho : ℝ) = 2200 ∧
      (ScalarStrictness.multiplierBound : ℝ) = 4 ∧
      LALM.initializedParameterRegion ScalarStrictness.regularity
        ScalarStrictness.beta ScalarStrictness.rho ScalarStrictness.initialPoint
        ScalarStrictness.initialMultiplier = ∅ ∧
      (ScalarStrictness.delta, ScalarStrictness.multiplierBound) ∈
        initializedParameterRegion ScalarStrictness.regularity ScalarStrictness.beta
          ScalarStrictness.rho ScalarStrictness.initialPoint
          ScalarStrictness.initialMultiplier := by
  obtain ⟨hregion, hunique, hfeasible, hnorm, _, _, _, _⟩ :=
    ScalarStrictness.witness_spec
  have hbaseEmpty :
      LALM.initializedParameterRegion ScalarStrictness.regularity
        ScalarStrictness.beta ScalarStrictness.rho ScalarStrictness.initialPoint
        ScalarStrictness.initialMultiplier = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro values hvalues
    rw [LALM.mem_initializedParameterRegion] at hvalues
    obtain ⟨base, hbeta, hrho, _, _⟩ := hvalues
    exact ScalarStrictness.noBaseParameters base hbeta hrho
  obtain ⟨hdelta, hbeta, hrho, hmultiplierBound⟩ :=
    ScalarStrictness.correctedParameters_coordinates
  have hcorrectedMem :
      (ScalarStrictness.delta, ScalarStrictness.multiplierBound) ∈
        initializedParameterRegion ScalarStrictness.regularity ScalarStrictness.beta
          ScalarStrictness.rho ScalarStrictness.initialPoint
          ScalarStrictness.initialMultiplier := by
    rw [mem_initializedParameterRegion]
    exact ⟨ScalarStrictness.correctedParameters, hbeta, hrho, hdelta,
      hmultiplierBound⟩
  exact ⟨hregion, hunique, hfeasible, hnorm, ScalarStrictness.delta_eq,
    ScalarStrictness.beta_eq, ScalarStrictness.rho_eq,
    ScalarStrictness.multiplierBound_eq, hbaseEmpty, hcorrectedMem⟩

/-- There is a globally regular scalar problem and common initialization for which
the NR-LALM parameter region is empty and the NR-LALM+SOC region is nonempty. -/
theorem strictParameterRegion :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : EqualityConstrained.Regularity f c)
      (beta rho : NNRealˣ)
      (x₀ : EuclideanSpace ℝ (Fin 1))
      (multiplier₀ : EuclideanSpace ℝ (Fin 1)),
      h.region = Set.univ ∧
        LALM.initializedParameterRegion h beta rho x₀ multiplier₀ = ∅ ∧
          (initializedParameterRegion h beta rho x₀ multiplier₀).Nonempty := by
  obtain ⟨hregion, _, _, _, _, _, _, _, hbaseEmpty, hcorrectedMem⟩ :=
    sourceStrictParameterRegion
  exact ⟨ScalarStrictness.objective, ScalarStrictness.constraint, ScalarStrictness.regularity,
    ScalarStrictness.beta, ScalarStrictness.rho, ScalarStrictness.initialPoint,
    ScalarStrictness.initialMultiplier, hregion, hbaseEmpty,
    ⟨(ScalarStrictness.delta, ScalarStrictness.multiplierBound), hcorrectedMem⟩⟩

end LALM.Correction
