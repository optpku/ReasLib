/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.VariationalObjective
public import ReasLib.MeasureTheory.Function.Lp

/-!
# Least-squares objectives on finite-measure domains

The objectives use the canonical inclusion from `Lᵖ` to `L¹` to evaluate
an extended-real penalty or distributional total variation.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- A quadratic-discrepancy `EReal`-valued regularized least-squares functional on
`Lᵖ(Ω)` with penalty `J` pulled back along the canonical inclusion
`Lᵖ(Ω) → L¹(Ω)` on a finite-measure domain. -/
@[expose] def regularizedLeastSquaresFunctional
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (J : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal) :
    MeasureTheory.Lp ℝ p (domainMeasure Ω) → EReal :=
  regularizedLeastSquaresPullback
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1) (show (1 : ENNReal) ≤ p from Fact.out))
    K g α J

/-- The defining formula for `regularizedLeastSquaresFunctional`. -/
theorem regularizedLeastSquaresFunctional_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (J : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    regularizedLeastSquaresFunctional K g α J f =
      ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) f) :=
  regularizedLeastSquaresPullback_apply
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1) (show (1 : ENNReal) ≤ p from Fact.out))
    K g α J f

/-- The specialization of `regularizedLeastSquaresFunctional` with
`J = totalVariation`. -/
@[expose] def tvRegularizedLeastSquaresFunctional
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ) :
    MeasureTheory.Lp ℝ p (domainMeasure Ω) → EReal :=
  regularizedLeastSquaresFunctional K g α totalVariation

/-- `tvRegularizedLeastSquaresFunctional` is the specialization of
`regularizedLeastSquaresFunctional` with `J = totalVariation`. -/
theorem tvRegularizedLeastSquaresFunctional_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    tvRegularizedLeastSquaresFunctional K g α f =
      ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) +
        (α : EReal) * totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) f) :=
  tvRegularizedLeastSquaresPullback_apply
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1) (show (1 : ENNReal) ≤ p from Fact.out))
    K g α f

section

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
  [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]

/- vogel | Chap08.Theorem_8_19 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_19.Objective
The regularized least-squares functional uses the canonical inclusion into `L¹`
to evaluate the penalty. Later Chapter 8 approximation files use this helper.
Its exact correspondence to the objective in equation (8.73) is left open here. -/
#check (_root_.VariationalRegularization.regularizedLeastSquaresPullback_apply
    (Ω := Ω) (p := p)
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1) (show (1 : ENNReal) ≤ p from Fact.out)) :
  ∀ (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ)
    (J : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)),
    regularizedLeastSquaresFunctional K g α J f =
      ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) f))

#check (_root_.VariationalRegularization.regularizedLeastSquaresPullback
    (Ω := Ω) (p := p)
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1) (show (1 : ENNReal) ≤ p from Fact.out)) :
  (MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) →
    MeasureTheory.Lp ℝ 2 (domainMeasure Ω) → ℝ →
    (MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal) →
    MeasureTheory.Lp ℝ p (domainMeasure Ω) → EReal)

#check (_root_.VariationalRegularization.tvRegularizedLeastSquaresPullback
    (Ω := Ω) (p := p)
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1) (show (1 : ENNReal) ≤ p from Fact.out)) :
  (MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) →
    MeasureTheory.Lp ℝ 2 (domainMeasure Ω) → ℝ → MeasureTheory.Lp ℝ p (domainMeasure Ω) → EReal)

#check (_root_.VariationalRegularization.tvRegularizedLeastSquaresPullback_apply
    (Ω := Ω) (p := p)
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1) (show (1 : ENNReal) ≤ p from Fact.out)) :
  ∀ (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)),
    tvRegularizedLeastSquaresFunctional K g α f =
      ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) f))

end

end VariationalRegularization
