/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import ReasLib.Analysis.Distribution.TotalVariation.Basic
public import ReasLib.Analysis.Distribution.TotalVariation.Lp
import Mathlib.Tactic.Positivity

/-!
# Variational least-squares objectives

On an open Euclidean domain, the objective adds a weighted extended-real penalty
to half the squared `L²` discrepancy. The penalty acts on the image of the input
under a supplied map from `Lᵖ` to `L¹`, and can be distributional total variation.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The extended-real least-squares objective for `K`, datum `g`, and real weight `α`
adds half the squared `L²` residual norm to the weighted penalty `J (toL1 f)`.
Here `toL1` maps `Lᵖ(Ω)` to `L¹(Ω)`. -/
@[expose] def regularizedLeastSquaresPullback
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    (toL1 : MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (J : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal) :
    MeasureTheory.Lp ℝ p (domainMeasure Ω) → EReal :=
  fun f ↦ ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J (toL1 f)

/-- At `f`, the penalized least-squares objective evaluates the penalty at `toL1 f`
and adds its weighted value to half the squared `L²` discrepancy. -/
theorem regularizedLeastSquaresPullback_apply
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    (toL1 : MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (J : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    regularizedLeastSquaresPullback toL1 K g α J f =
      ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J (toL1 f) := rfl

/-- The least-squares objective whose penalty is the distributional total variation
of the image under `toL1`. -/
@[expose] def tvRegularizedLeastSquaresPullback
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    (toL1 : MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ) :
    MeasureTheory.Lp ℝ p (domainMeasure Ω) → EReal :=
  regularizedLeastSquaresPullback toL1 K g α totalVariation

/-- The total-variation objective at `f` is half the squared `L²` discrepancy
plus `α` times the distributional total variation of `toL1 f`. -/
theorem tvRegularizedLeastSquaresPullback_apply
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    (toL1 : MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    tvRegularizedLeastSquaresPullback toL1 K g α f =
      ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) +
        (α : EReal) * totalVariation (toL1 f) := rfl

/-- For nonnegative weight α, an upper bound of TV plus e on J at the pullback point
bounds the penalized least-squares objective by the TV objective plus α times e. -/
lemma regularizedPullback_le_tvPullback_add_of_penalty_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    (toL1 : MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα0 : 0 ≤ α)
    (J : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal)
    (e : ℝ)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (hJ :
      J (toL1 f) ≤
        totalVariation (toL1 f) + ((e : ℝ) : EReal)) :
    regularizedLeastSquaresPullback toL1 K g α J f ≤
      tvRegularizedLeastSquaresPullback toL1 K g α f + (α : EReal) * ((e : ℝ) : EReal) := by
  rw [regularizedLeastSquaresPullback_apply, tvRegularizedLeastSquaresPullback_apply]
  have hαE : (0 : EReal) ≤ (α : EReal) := by exact_mod_cast hα0
  have hmul : (α : EReal) * J (toL1 f) ≤
      (α : EReal) * (totalVariation (toL1 f) + (e : EReal)) :=
    mul_le_mul_of_nonneg_left hJ hαE
  rw [EReal.left_distrib_of_nonneg_of_ne_top hαE (EReal.coe_ne_top α)] at hmul
  rw [add_assoc]
  exact add_le_add le_rfl hmul

/-- For nonnegative weight α, an upper bound of J plus e on TV at the pullback point
bounds the TV least-squares objective by the penalized objective plus α times e. -/
lemma tvPullback_le_regularizedPullback_add_of_tv_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    (toL1 : MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα0 : 0 ≤ α)
    (J : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal)
    (e : ℝ)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (hTV :
      totalVariation (toL1 f) ≤
        J (toL1 f) + ((e : ℝ) : EReal)) :
    tvRegularizedLeastSquaresPullback toL1 K g α f ≤
      regularizedLeastSquaresPullback toL1 K g α J f + (α : EReal) * ((e : ℝ) : EReal) := by
  rw [tvRegularizedLeastSquaresPullback_apply, regularizedLeastSquaresPullback_apply]
  have hαE : (0 : EReal) ≤ (α : EReal) := by exact_mod_cast hα0
  have hmul : (α : EReal) * totalVariation (toL1 f) ≤
      (α : EReal) * (J (toL1 f) + (e : EReal)) :=
    mul_le_mul_of_nonneg_left hTV hαE
  rw [EReal.left_distrib_of_nonneg_of_ne_top hαE (EReal.coe_ne_top α)] at hmul
  rw [add_assoc]
  exact add_le_add le_rfl hmul

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
  [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]

/-- For positive TV weight, the squared L² discrepancy with total variation
pulled back along the inclusion to L¹ is lower semicontinuous on Lᵖ. -/
theorem tvRegularizedLeastSquares_lowerSemicontinuous
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) {α : ℝ} (hα : 0 < α) :
    LowerSemicontinuous (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α) := by
  have hq : Continuous (fun f : MeasureTheory.Lp ℝ p (domainMeasure Ω) ↦
      ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (((K.continuous.sub continuous_const).norm.pow 2).div_const 2)
  have hm : Continuous (fun t : EReal ↦ (α : EReal) * t) := by
    apply continuous_iff_continuousAt.2
    intro t
    have hαne : (α : EReal) ≠ 0 := by exact_mod_cast hα.ne'
    exact (EReal.continuousAt_mul (p := ((α : EReal), t))
      (Or.inl hαne) (Or.inl hαne)
      (Or.inl (EReal.coe_ne_bot α)) (Or.inl (EReal.coe_ne_top α))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have ht := hm.comp_lowerSemicontinuous
    (totalVariation_inclusion_lowerSemicontinuous (Ω := Ω) (p := p))
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by exact_mod_cast hα.le))
  exact hq.lowerSemicontinuous.add' ht fun f ↦
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))

/-- The TV-regularized least-squares objective on Lᵖ is nonnegative at every
point when the weight is nonnegative. -/
theorem tvRegularizedLeastSquares_nonneg
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) {α : ℝ} (hα : 0 ≤ α)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    0 ≤ tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α f := by
  rw [tvRegularizedLeastSquaresPullback_apply]
  exact add_nonneg (by positivity) (mul_nonneg (by exact_mod_cast hα) (totalVariation_nonneg _))

/-- A finite TV-regularized objective value at positive weight implies finite
total variation of the included L¹ function. -/
theorem totalVariation_ne_top_of_tvObjective_lt_top
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) {α : ℝ} (hα : 0 < α)
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hf : tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α f < ⊤) :
    totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) ≠ ⊤ := by
  intro htv
  rw [tvRegularizedLeastSquaresPullback_apply, htv] at hf
  simp [EReal.coe_mul_top_of_pos hα] at hf

/-- Finite total variation of the included L¹ function gives a finite
TV-regularized least-squares objective value for any real weight. -/
theorem tvObjective_lt_top_of_totalVariation_lt_top
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ)
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hf : totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) < ⊤) :
    tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α f < ⊤ := by
  rw [tvRegularizedLeastSquaresPullback_apply, ← totalVariation_inclusion_coe_toReal hf.ne,
    ← EReal.coe_mul, ← EReal.coe_add]
  exact EReal.coe_lt_top _

end VariationalRegularization
