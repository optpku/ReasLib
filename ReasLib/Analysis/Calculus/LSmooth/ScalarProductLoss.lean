/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LSmooth.GradientBounds
public import ReasLib.Analysis.Calculus.Gradient.ProdL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smoothness of the squared scalar product loss

For the loss `(x, y) ↦ (1 / 2) * (x * y)²`, each frozen-coordinate slice
has a globally Lipschitz gradient with modulus `max 1 (|c|²)`, where
`c` is the frozen coordinate. The joint gradient on the ℓ² product is
Lipschitz on each bounded set. Its first component changes by `y²` between
`(0, y)` and `(1, y)`, so the joint gradient admits no global Lipschitz
constant.
-/

public section

namespace ReasLib

open scoped NNReal

/-- The gradient of the frozen scalar loss is
multiplication by the square of the frozen coordinate. -/
private lemma gradientFrozenScalarLoss (frozen point : ℝ) :
    gradient (fun input : ℝ ↦ (1 / 2 : ℝ) * (input * frozen) ^ 2) point =
      point * frozen ^ 2 := by
  -- Differentiate the polynomial, then identify the real gradient with the derivative.
  rw [gradient_eq_deriv']
  refine (((((hasDerivAt_id' point).mul_const frozen).pow 2).const_mul (1 / 2)).congr_deriv
    ?_).deriv
  ring

/-- The frozen scalar loss is smooth with a
gradient Lipschitz modulus of `max 1 (‖frozen‖₊ ^ 2)`. -/
private lemma frozenScalarLossSliceSmooth :
    ReasLib.SliceHasLipschitzGradient (fun frozen input : ℝ ↦ (1 / 2 : ℝ) * (input * frozen) ^ 2)
      (fun frozen ↦ max 1 (‖frozen‖₊ ^ 2)) := by
  refine (ReasLib.sliceHasLipschitzGradient_iff _ _).mpr ?_
  intro frozen
  constructor
  · -- Each slice is polynomial in the free coordinate.
    fun_prop
  · -- Factor the gradient difference and bound its constant multiplier by the modulus.
    intro left right
    have hfactor : left * frozen ^ 2 - right * frozen ^ 2 =
        (left - right) * frozen ^ 2 := (sub_mul _ _ _).symm
    have hcurvature : frozen ^ 2 ≤ ((max 1 (‖frozen‖₊ ^ 2) : NNReal) : ℝ) := by
      have hle : ‖frozen‖₊ ^ 2 ≤ max (1 : NNReal) (‖frozen‖₊ ^ 2) := le_max_right _ _
      simpa only [NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, sq_abs] using
        (NNReal.coe_le_coe.mpr hle)
    rw [gradientFrozenScalarLoss, gradientFrozenScalarLoss, hfactor, norm_mul,
      Real.norm_eq_abs (frozen ^ 2), abs_of_nonneg (sq_nonneg frozen), mul_comm ‖left - right‖]
    exact mul_le_mul_of_nonneg_right hcurvature (norm_nonneg _)

/-- The one-entry, zero-data factorization loss has globally
Lipschitz partial gradients on the frozen slices, with moduli depending on the frozen
coordinate. The floor of `1` keeps the moduli positive even at a zero coordinate. -/
theorem scalarProductLoss_sliceSmooth :
    let loss : ℝ × ℝ → ℝ := fun point ↦ (1 / 2 : ℝ) * (point.1 * point.2) ^ 2
    let modulus : ℝ → NNReal := fun frozen ↦ max 1 (‖frozen‖₊ ^ 2)
    ReasLib.SliceHasLipschitzGradient (fun right left ↦ loss (left, right)) modulus ∧
      ReasLib.SliceHasLipschitzGradient (fun left right ↦ loss (left, right)) modulus := by
  -- Swapping the two factors leaves the loss unchanged, so one estimate covers both slices.
  dsimp only
  constructor
  · exact frozenScalarLossSliceSmooth
  · simpa only [mul_comm] using frozenScalarLossSliceSmooth

/-- The scalar product loss on `ℝ × ℝ` is `C¹`. -/
private lemma contDiffScalarLoss :
    ContDiff ℝ 1 (fun point : ℝ × ℝ ↦ (1 / 2 : ℝ) * (point.1 * point.2) ^ 2) := by
  -- Both coordinate projections and the polynomial in them are smooth.
  fun_prop

/-- The joint scalar gradient is the lifted pair
of the two block derivatives. -/
private lemma scalarJointGradient_apply (point : WithLp 2 (ℝ × ℝ)) :
    gradient ((fun coords : ℝ × ℝ ↦ (1 / 2 : ℝ) * (coords.1 * coords.2) ^ 2) ∘
      WithLp.ofLp) point =
      WithLp.toLp 2 (point.fst * point.snd ^ 2, point.snd * point.fst ^ 2) := by
  -- Compute both components using the frozen loss, commuting the second slice's factors.
  refine (WithLp.gradient_comp_ofLp_toLp _ point.fst point.snd
    contDiffScalarLoss.differentiable_one.differentiableAt).trans ?_
  simp only [gradientFrozenScalarLoss, mul_comm point.fst]

/-- The joint gradient is `C¹` in the ℓ² product. -/
private lemma contDiffScalarJointGradient :
    ContDiff ℝ 1 (gradient ((fun coords : ℝ × ℝ ↦ (1 / 2 : ℝ) * (coords.1 * coords.2) ^ 2) ∘
      WithLp.ofLp (p := 2))) := by
  -- Prove regularity of the coordinate polynomials before lifting the pair to the ℓ² product.
  simp only [funext scalarJointGradient_apply]
  let equiv := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have fstSmooth : ContDiff ℝ 1 (fun point : WithLp 2 (ℝ × ℝ) ↦ point.fst) :=
    (WithLp.fstL 2 ℝ ℝ ℝ).contDiff
  have sndSmooth : ContDiff ℝ 1 (fun point : WithLp 2 (ℝ × ℝ) ↦ point.snd) :=
    (WithLp.sndL 2 ℝ ℝ ℝ).contDiff
  exact equiv.symm.contDiff.comp ((fstSmooth.mul (sndSmooth.pow 2)).prodMk
    (sndSmooth.mul (fstSmooth.pow 2)))

/-- The real scalar product loss is C¹. Its lift to the ℓ² product is differentiable
everywhere, and its gradient admits a positive Lipschitz constant on each bounded set. -/
theorem scalarProductLoss_jointSmooth :
    let loss : ℝ × ℝ → ℝ := fun point ↦ (1 / 2 : ℝ) * (point.1 * point.2) ^ 2
    let jointLoss : WithLp 2 (ℝ × ℝ) → ℝ := loss ∘ WithLp.ofLp
    ContDiff ℝ 1 loss ∧ ReasLib.HasLipschitzGradientOnBounded jointLoss := by
  dsimp only
  -- The loss stays differentiable under the change of product norm.
  refine ⟨contDiffScalarLoss, ?_, ?_⟩
  · exact contDiffScalarLoss.differentiable_one.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).differentiable
  · -- Obtain one Lipschitz constant on the compact closure and restrict it to the bounded set.
    intro boundedSet hbounded
    obtain ⟨constant, hconstant⟩ :=
      LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hbounded.isCompact_closure
        contDiffScalarJointGradient.locallyLipschitz.locallyLipschitzOn
    exact ⟨max 1 constant, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      (hconstant.mono subset_closure).weaken (le_max_right _ _)⟩

/-- The joint gradient of the real scalar product loss in the ℓ² product has no global
Lipschitz modulus. -/
theorem scalarProductLoss_noGlobalModulus :
    let loss : ℝ × ℝ → ℝ := fun point ↦ (1 / 2 : ℝ) * (point.1 * point.2) ^ 2
    let jointLoss : WithLp 2 (ℝ × ℝ) → ℝ := loss ∘ WithLp.ofLp
    ¬ (∃ modulus : NNReal, LipschitzWith modulus (gradient jointLoss)) := by
  dsimp only
  rintro ⟨modulus, hmodulus⟩
  -- Use a unit horizontal displacement at a height whose squared curvature exceeds the modulus.
  let height : ℝ := modulus + 1
  let left := WithLp.toLp 2 ((1 : ℝ), height)
  let right := WithLp.toLp 2 ((0 : ℝ), height)
  have hdist : dist left right = 1 := by
    rw [WithLp.prod_dist_eq_of_L2]
    norm_num [left, right, Real.dist_eq]
  have hbound := hmodulus.dist_le_mul left right
  rw [hdist, mul_one, scalarJointGradient_apply, scalarJointGradient_apply] at hbound
  -- The output distance is at least the distance between the first gradient components.
  have hfirst := (WithLp.dist_fst_le _ _).trans hbound
  have hcurvature : height ^ 2 ≤ (modulus : ℝ) := by
    simpa only [left, right, WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq,
      one_mul, zero_mul, sub_zero, abs_of_nonneg (sq_nonneg height)] using hfirst
  have hnonneg := modulus.coe_nonneg
  dsimp only [height] at hcurvature
  nlinarith [sq_nonneg (modulus : ℝ)]

end ReasLib
