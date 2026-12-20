/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

import ReasLib.Analysis.Calculus.FDeriv.Estimates
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regularity for equality-constrained optimization

The constraint gradient is the adjoint of the Fréchet derivative of the
constraint map. In finite dimensions, an injective limiting constraint gradient
gives an eventual uniform lower norm bound along converging points.

`EqualityConstrained.Regularity` packages differentiability, a lower bound for
the objective, uniform bounds and Lipschitz estimates for the gradients, and
a positive modulus for linear independence of the constraint gradients on an
open region. The module derives derivative estimates and supplies measurable
extensions by zero of the constraint map and selected derivative data.
-/

public section

open scoped ContDiff Gradient InnerProductSpace NNReal

namespace EqualityConstrained

variable {n m : ℕ}

/-- The constraint-gradient operator, represented as the adjoint of the Fréchet derivative. -/
noncomputable abbrev constraintGradient
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.adjoint (fderiv ℝ c x)

/-- The constraint-gradient operator is the adjoint of the Fréchet derivative. -/
theorem constraintGradient_def
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    constraintGradient c x = ContinuousLinearMap.adjoint (fderiv ℝ c x) := rfl

section

open Filter

variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {xStar : EuclideanSpace ℝ (Fin n)}

/-- Taking one derivative from class one leaves class zero. -/
private lemma zero_add_one_le_one_enat : (0 : ℕ∞ω) + 1 ≤ 1 := by
  norm_num

/-- Taking adjoints preserves the differentiability class of the constraint derivative,
giving a constraint-gradient operator of the same class. -/
lemma contDiff_constraintGradient_of_fderiv {k : ℕ∞ω}
    (h_cderiv : ContDiff ℝ k (fderiv ℝ c)) :
    ContDiff ℝ k (constraintGradient c) := by
  have h_adjoint : IsBoundedLinearMap ℝ
      (ContinuousLinearMap.adjoint :
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →
          EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    refine (⟨?_, ?_⟩ : IsLinearMap ℝ _).with_bound 1 ?_
    · intro A B
      exact map_add ContinuousLinearMap.adjoint A B
    · intro r A
      simp only [map_smul]
    · intro A
      simpa only [LinearIsometryEquiv.norm_map, one_mul] using
        (le_refl (‖A‖ : ℝ))
  simpa only [constraintGradient_def, Function.comp_def] using
    h_adjoint.contDiff.comp h_cderiv

/-- For a continuously differentiable constraint map, injectivity of the constraint gradient
at the limit gives a uniform positive lower bound along a converging family. -/
lemma constraintGradient_lowerBound_eventually
    {alpha : Type*} {l : Filter alpha}
    {x : alpha → EuclideanSpace ℝ (Fin n)}
    (hc : ContDiff ℝ 1 c)
    (h_injective : Function.Injective
      (constraintGradient c xStar))
    (h_x : Tendsto x l (nhds xStar)) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ᶠ a in l,
      ∀ u : EuclideanSpace ℝ (Fin m),
        kappa * ‖u‖ ≤ ‖constraintGradient c (x a) u‖ := by
  -- Finite dimensionality turns injectivity into a quantitative lower bound
  -- at the reference point.
  obtain ⟨K, -, h_antilipschitz⟩ :=
    (constraintGradient c xStar).toLinearMap.injective_iff_antilipschitz.mp
      h_injective
  obtain ⟨kappa, h_kappa, h_lower⟩ :=
    antilipschitzWith_iff_exists_mul_le_norm.mp ⟨K, h_antilipschitz⟩
  have h_cderiv : ContDiff ℝ 0 (fderiv ℝ c) :=
    hc.fderiv_right zero_add_one_le_one_enat
  have h_constraintGradient :
      Continuous (constraintGradient c) :=
    (contDiff_constraintGradient_of_fderiv h_cderiv).continuous
  have h_operatorTendsto : Tendsto
      (fun a ↦ constraintGradient c (x a)) l
      (nhds (constraintGradient c xStar)) :=
    h_constraintGradient.continuousAt.tendsto.comp h_x
  have h_close : ∀ᶠ a in l,
      ‖constraintGradient c (x a) -
        constraintGradient c xStar‖ < kappa / 2 :=
    h_operatorTendsto (eventually_norm_sub_lt _ (half_pos h_kappa))
  refine ⟨kappa / 2, half_pos h_kappa, ?_⟩
  filter_upwards [h_close] with a ha
  intro u
  -- Operator-norm continuity preserves half of the reference lower bound.
  have h_difference :
      ‖(constraintGradient c xStar -
          constraintGradient c (x a)) u‖ ≤
        (kappa / 2) * ‖u‖ := by
    calc
      ‖(constraintGradient c xStar -
          constraintGradient c (x a)) u‖ ≤
          ‖constraintGradient c xStar -
            constraintGradient c (x a)‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (kappa / 2) * ‖u‖ := by
        apply mul_le_mul_of_nonneg_right
        · simpa only [norm_sub_rev] using ha.le
        · exact norm_nonneg u
  have h_triangle :
      ‖constraintGradient c xStar u‖ ≤
        ‖constraintGradient c (x a) u‖ +
          ‖(constraintGradient c xStar -
            constraintGradient c (x a)) u‖ := by
    calc
      ‖constraintGradient c xStar u‖ =
          ‖constraintGradient c (x a) u +
            (constraintGradient c xStar -
              constraintGradient c (x a)) u‖ := by
        congr 1
        simp only [sub_apply]
        abel
      _ ≤ _ := norm_add_le _ _
  calc
    (kappa / 2) * ‖u‖ = kappa * ‖u‖ - (kappa / 2) * ‖u‖ := by ring
    _ ≤ ‖constraintGradient c xStar u‖ -
        ‖(constraintGradient c xStar -
          constraintGradient c (x a)) u‖ :=
      sub_le_sub (h_lower u) h_difference
    _ ≤ ‖constraintGradient c (x a) u‖ :=
      sub_le_iff_le_add.mpr h_triangle

end

/-- A nonempty open region and strictly positive uniform regularity bounds for a
smooth equality-constrained problem. -/
structure Regularity
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) where
  /-- The region on which the uniform estimates hold. -/
  region : Set (EuclideanSpace ℝ (Fin n))
  /-- A uniform lower bound for the objective. -/
  objectiveLower : ℝ
  /-- A uniform bound for the norm of the objective gradient. -/
  gradientBound : ℝ≥0
  /-- A Lipschitz constant for the objective gradient. -/
  gradientLipschitz : ℝ≥0
  /-- A uniform operator-norm bound for the constraint gradient. -/
  constraintGradientBound : ℝ≥0
  /-- A Lipschitz constant for the constraint gradient. -/
  constraintGradientLipschitz : ℝ≥0
  /-- A uniform positive lower modulus for the constraint gradient. -/
  licqModulus : NNRealˣ
  /-- The chosen region is nonempty. -/
  nonempty_region : region.Nonempty
  /-- The chosen region is open. -/
  isOpen_region : IsOpen region
  /-- The objective-gradient norm bound is strictly positive. -/
  gradientBound_pos : 0 < gradientBound
  /-- The objective-gradient Lipschitz bound is strictly positive. -/
  gradientLipschitz_pos : 0 < gradientLipschitz
  /-- The constraint-gradient norm bound is strictly positive. -/
  constraintGradientBound_pos : 0 < constraintGradientBound
  /-- The constraint-gradient Lipschitz bound is strictly positive. -/
  constraintGradientLipschitz_pos : 0 < constraintGradientLipschitz
  /-- The objective is differentiable throughout the chosen region. -/
  differentiableOn_objective : DifferentiableOn ℝ f region
  /-- The constraint map is differentiable throughout the chosen region. -/
  differentiableOn_constraint : DifferentiableOn ℝ c region
  /-- The objective is bounded below on the chosen region. -/
  objectiveLower_le (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ region) : objectiveLower ≤ f x
  /-- The objective gradient is uniformly bounded on the chosen region. -/
  norm_gradient_le (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ region) :
    ‖∇ f x‖ ≤ gradientBound
  /-- The objective gradient is Lipschitz on the chosen region. -/
  lipschitzOn_gradient : LipschitzOnWith gradientLipschitz (∇ f) region
  /-- The constraint gradient is uniformly bounded in operator norm on the chosen region. -/
  norm_constraintGradient_le (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ region) :
    ‖constraintGradient c x‖ ≤ constraintGradientBound
  /-- The constraint gradient is Lipschitz on the chosen region. -/
  lipschitzOn_constraintGradient :
    LipschitzOnWith constraintGradientLipschitz (constraintGradient c) region
  /-- The constraint gradient has the stated uniform lower norm bound. -/
  licqLowerBound (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ region)
      (u : EuclideanSpace ℝ (Fin m)) :
    licqModulus * ‖u‖ ≤ ‖constraintGradient c x u‖

namespace Regularity

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Construct a regularity certificate from explicit witnesses for all uniform bounds. -/
def ofBounds
    (region : Set (EuclideanSpace ℝ (Fin n))) (objectiveLower : ℝ)
    (gradientBound gradientLipschitz constraintGradientBound
      constraintGradientLipschitz : ℝ≥0) (licqModulus : NNRealˣ)
    (nonempty_region : region.Nonempty) (isOpen_region : IsOpen region)
    (gradientBound_pos : 0 < gradientBound)
    (gradientLipschitz_pos : 0 < gradientLipschitz)
    (constraintGradientBound_pos : 0 < constraintGradientBound)
    (constraintGradientLipschitz_pos : 0 < constraintGradientLipschitz)
    (differentiableOn_objective : DifferentiableOn ℝ f region)
    (differentiableOn_constraint : DifferentiableOn ℝ c region)
    (objectiveLower_le : ∀ x ∈ region, objectiveLower ≤ f x)
    (norm_gradient_le : ∀ x ∈ region, ‖∇ f x‖ ≤ gradientBound)
    (lipschitzOn_gradient : LipschitzOnWith gradientLipschitz (∇ f) region)
    (norm_constraintGradient_le :
      ∀ x ∈ region, ‖constraintGradient c x‖ ≤ constraintGradientBound)
    (lipschitzOn_constraintGradient :
      LipschitzOnWith constraintGradientLipschitz (constraintGradient c) region)
    (licqLowerBound : ∀ x ∈ region, ∀ u : EuclideanSpace ℝ (Fin m),
      licqModulus * ‖u‖ ≤ ‖constraintGradient c x u‖) :
    Regularity f c :=
  { region
    objectiveLower
    gradientBound
    gradientLipschitz
    constraintGradientBound
    constraintGradientLipschitz
    licqModulus
    nonempty_region
    isOpen_region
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
    lipschitzOn_constraintGradient
    licqLowerBound }

/-- The structured LICQ modulus is strictly positive. -/
theorem licqModulus_pos (h : Regularity f c) : 0 < h.licqModulus.val :=
  pos_iff_ne_zero.2 h.licqModulus.ne_zero

/-- A regularity certificate gives a nonempty open region where the objective and constraint
map are differentiable and the objective is bounded below. The objective gradient and the
constraint-gradient operator satisfy uniform norm and Lipschitz bounds with positive constants.
The constraint-gradient operator also satisfies a uniform lower norm bound with a positive
LICQ modulus. -/
theorem spec (h : Regularity f c) :
    h.region.Nonempty ∧ IsOpen h.region ∧
      (DifferentiableOn ℝ f h.region ∧ DifferentiableOn ℝ c h.region) ∧
      ((0 : ℝ) < h.gradientBound ∧ (0 : ℝ) < h.gradientLipschitz ∧
        (0 : ℝ) < h.constraintGradientBound ∧
        (0 : ℝ) < h.constraintGradientLipschitz ∧
        0 < h.licqModulus.val) ∧
      ((∀ x ∈ h.region, h.objectiveLower ≤ f x) ∧
        (∀ x ∈ h.region, ‖∇ f x‖ ≤ h.gradientBound) ∧
        LipschitzOnWith h.gradientLipschitz (∇ f) h.region ∧
        (∀ x ∈ h.region, ‖constraintGradient c x‖ ≤ h.constraintGradientBound) ∧
        LipschitzOnWith h.constraintGradientLipschitz (constraintGradient c) h.region ∧
        ∀ x ∈ h.region, ∀ u : EuclideanSpace ℝ (Fin m),
          h.licqModulus * ‖u‖ ≤ ‖constraintGradient c x u‖) :=
  ⟨h.nonempty_region, h.isOpen_region,
    ⟨h.differentiableOn_objective, h.differentiableOn_constraint⟩,
    ⟨NNReal.coe_pos.2 h.gradientBound_pos,
      NNReal.coe_pos.2 h.gradientLipschitz_pos,
      NNReal.coe_pos.2 h.constraintGradientBound_pos,
      NNReal.coe_pos.2 h.constraintGradientLipschitz_pos,
      h.licqModulus_pos⟩,
    ⟨h.objectiveLower_le, h.norm_gradient_le, h.lipschitzOn_gradient,
      h.norm_constraintGradient_le, h.lipschitzOn_constraintGradient, h.licqLowerBound⟩⟩

/-- Every point of the open regularity region is a differentiability point of the objective. -/
theorem differentiableAt_objective (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) :
    DifferentiableAt ℝ f x :=
  (h.differentiableOn_objective x hx).differentiableAt (h.isOpen_region.mem_nhds hx)

/-- Every point of the open regularity region is a differentiability point of the constraint map. -/
theorem differentiableAt_constraint (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) :
    DifferentiableAt ℝ c x :=
  (h.differentiableOn_constraint x hx).differentiableAt (h.isOpen_region.mem_nhds hx)

/-- On the regularity region, `fderiv ℝ f x` is the derivative of the objective at `x`. -/
theorem hasFDerivAt_objective (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) :
    HasFDerivAt f (fderiv ℝ f x) x :=
  (h.differentiableAt_objective hx).hasFDerivAt

/-- On the regularity region, `fderiv ℝ c x` is the derivative of the constraint map at `x`. -/
theorem hasFDerivAt_constraint (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) :
    HasFDerivAt c (fderiv ℝ c x) x :=
  (h.differentiableAt_constraint hx).hasFDerivAt

/-- The objective is continuous on the regularity region. -/
theorem continuousOn_objective (h : Regularity f c) : ContinuousOn f h.region :=
  h.differentiableOn_objective.continuousOn

/-- The constraint map is continuous on the regularity region. -/
theorem continuousOn_constraint (h : Regularity f c) : ContinuousOn c h.region :=
  h.differentiableOn_constraint.continuousOn

/-- The objective is continuous at every point of the open regularity region. -/
theorem continuousAt_objective (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) : ContinuousAt f x :=
  (h.differentiableAt_objective hx).continuousAt

/-- The constraint map is continuous at every point of the open regularity region. -/
theorem continuousAt_constraint (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) : ContinuousAt c x :=
  (h.differentiableAt_constraint hx).continuousAt

/-- The objective gradient is continuous on the regularity region. -/
theorem continuousOn_gradient (h : Regularity f c) : ContinuousOn (∇ f) h.region :=
  h.lipschitzOn_gradient.continuousOn

/-- The constraint-gradient operator is continuous on the regularity region. -/
theorem continuousOn_constraintGradient (h : Regularity f c) :
    ContinuousOn (constraintGradient c) h.region :=
  h.lipschitzOn_constraintGradient.continuousOn

/-- The objective gradient is continuous at every point of the open regularity region. -/
theorem continuousAt_gradient (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) : ContinuousAt (∇ f) x :=
  h.continuousOn_gradient.continuousAt (h.isOpen_region.mem_nhds hx)

/-- The constraint-gradient operator is continuous at every point of the open regularity region. -/
theorem continuousAt_constraintGradient (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) :
    ContinuousAt (constraintGradient c) x :=
  h.continuousOn_constraintGradient.continuousAt (h.isOpen_region.mem_nhds hx)

/-- The objective derivative is Lipschitz on the regularity region. -/
theorem lipschitzOn_objectiveFDeriv (h : Regularity f c) :
    LipschitzOnWith h.gradientLipschitz (fderiv ℝ f) h.region := by
  intro x hx y hy
  simpa only [← toDual_gradient, LinearIsometryEquiv.edist_map] using
    h.lipschitzOn_gradient hx hy

/-- A segment in the regularity region gives a quadratic upper Taylor estimate
for the signed objective increment, with half the gradient Lipschitz constant. -/
lemma objectiveChange_le
    (h : EqualityConstrained.Regularity f c)
    (x y : EuclideanSpace ℝ (Fin n))
    (hsegment : segment ℝ x y ⊆ h.region) :
    f y - f x ≤
      ⟪gradient f x, y - x⟫_ℝ +
        (h.gradientLipschitz : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  -- Bound the signed Taylor remainder by its norm, then use the segment estimate.
  have hremainder := norm_sub_sub_fderiv_le_of_lipschitzOnWith f h.gradientLipschitz h.region x y
    (fun _ hz ↦ h.differentiableAt_objective hz) h.lipschitzOn_objectiveFDeriv hsegment
  have hsigned :
      f y - f x - fderiv ℝ f x (y - x) ≤
        ‖f y - f x - fderiv ℝ f x (y - x)‖ := by
    simpa only [Real.norm_eq_abs] using
      (le_abs_self (f y - f x - fderiv ℝ f x (y - x)))
  rw [← inner_gradient_left] at hremainder hsigned
  linarith

/-- The constraint derivative is Lipschitz on the regularity region. -/
theorem lipschitzOn_constraintFDeriv (h : Regularity f c) :
    LipschitzOnWith h.constraintGradientLipschitz (fderiv ℝ c) h.region := by
  intro x hx y hy
  simpa only [constraintGradient_def, LinearIsometryEquiv.edist_map] using
    h.lipschitzOn_constraintGradient hx hy

/-- The objective derivative is continuous on the regularity region. -/
theorem continuousOn_objectiveFDeriv (h : Regularity f c) :
    ContinuousOn (fderiv ℝ f) h.region :=
  h.lipschitzOn_objectiveFDeriv.continuousOn

/-- The constraint derivative is continuous on the regularity region. -/
theorem continuousOn_constraintFDeriv (h : Regularity f c) :
    ContinuousOn (fderiv ℝ c) h.region :=
  h.lipschitzOn_constraintFDeriv.continuousOn

/-- The objective gradient extended by zero outside the regularity region. -/
noncomputable def objectiveGradientExtension (h : Regularity f c) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  @Set.piecewise _ _ h.region (gradient f) (fun _ ↦ 0)
    (fun x ↦ Classical.propDecidable (x ∈ h.region))

/-- The objective-gradient extension agrees with the true gradient in the regularity region. -/
theorem objectiveGradientExtension_eq (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) :
    h.objectiveGradientExtension x = gradient f x := by
  classical
  simp only [objectiveGradientExtension, Set.piecewise, ite_eq_left hx]

/-- The zero extension of the objective gradient is globally measurable. -/
theorem measurable_objectiveGradientExtension (h : Regularity f c) :
    Measurable h.objectiveGradientExtension := by
  classical
  simpa only [objectiveGradientExtension] using
    h.continuousOn_gradient.measurable_piecewise
      continuous_const.continuousOn h.isOpen_region.measurableSet

/-- The constraint map extended by zero outside the regularity region. -/
noncomputable def constraintExtension (h : Regularity f c) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
  @Set.piecewise _ _ h.region c (fun _ ↦ 0)
    (fun x ↦ Classical.propDecidable (x ∈ h.region))

/-- The constraint extension agrees with the true constraint in the regularity region. -/
theorem constraintExtension_eq (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) :
    h.constraintExtension x = c x := by
  classical
  simp only [constraintExtension, Set.piecewise, ite_eq_left hx]

/-- The zero extension of the constraint map is globally measurable. -/
theorem measurable_constraintExtension (h : Regularity f c) :
    Measurable h.constraintExtension := by
  classical
  simpa only [constraintExtension] using
    h.continuousOn_constraint.measurable_piecewise
      continuous_const.continuousOn h.isOpen_region.measurableSet

/-- The constraint derivative extended by zero outside the regularity region. -/
noncomputable def constraintFDerivExtension (h : Regularity f c) :
    EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  @Set.piecewise _ _ h.region (fderiv ℝ c) (fun _ ↦ 0)
    (fun x ↦ Classical.propDecidable (x ∈ h.region))

/-- The constraint-derivative extension agrees with `fderiv ℝ c` in the regularity region. -/
theorem constraintFDerivExtension_eq (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) :
    h.constraintFDerivExtension x = fderiv ℝ c x := by
  classical
  simp only [constraintFDerivExtension, Set.piecewise, ite_eq_left hx]

/-- The zero extension of the constraint derivative is globally measurable. -/
theorem measurable_constraintFDerivExtension (h : Regularity f c) :
    Measurable h.constraintFDerivExtension := by
  classical
  simpa only [constraintFDerivExtension] using
    h.continuousOn_constraintFDeriv.measurable_piecewise
      continuous_const.continuousOn h.isOpen_region.measurableSet

/-- The constraint-gradient operator extended by zero outside the regularity region. -/
noncomputable def constraintGradientExtension (h : Regularity f c) :
    EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  @Set.piecewise _ _ h.region (constraintGradient c) (fun _ ↦ 0)
    (fun x ↦ Classical.propDecidable (x ∈ h.region))

/-- The constraint-gradient extension agrees with the true operator in the regularity region. -/
theorem constraintGradientExtension_eq (h : Regularity f c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ h.region) :
    h.constraintGradientExtension x = constraintGradient c x := by
  classical
  simp only [constraintGradientExtension, Set.piecewise, ite_eq_left hx]

/-- The zero extension of the constraint-gradient operator is globally measurable. -/
theorem measurable_constraintGradientExtension (h : Regularity f c) :
    Measurable h.constraintGradientExtension := by
  classical
  simpa only [constraintGradientExtension] using
    h.continuousOn_constraintGradient.measurable_piecewise
      continuous_const.continuousOn h.isOpen_region.measurableSet

/-- The uniform lower norm bound gives the canonical antilipschitz estimate. -/
theorem constraintGradientAntilipschitz
    (h : Regularity f c) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ h.region) :
    AntilipschitzWith h.licqModulus⁻¹ (constraintGradient c x) := by
  refine (constraintGradient c x).antilipschitz_of_bound fun u ↦ ?_
  rw [NNReal.coe_inv]
  have hInverseNonnegative : 0 ≤ (h.licqModulus : ℝ)⁻¹ := by
    positivity
  calc
    ‖u‖ = (h.licqModulus : ℝ)⁻¹ * ((h.licqModulus : ℝ) * ‖u‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_pos.2 h.licqModulus_pos).ne', one_mul]
    _ ≤ (h.licqModulus : ℝ)⁻¹ * ‖constraintGradient c x u‖ :=
      mul_le_mul_of_nonneg_left (h.licqLowerBound x hx u) hInverseNonnegative

/-- The uniform LICQ bound makes every constraint-gradient operator injective. -/
theorem constraintGradientInjective
    (h : Regularity f c) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ h.region) :
    Function.Injective (constraintGradient c x) :=
  (constraintGradientAntilipschitz h x hx).injective

end Regularity

end EqualityConstrained

end
