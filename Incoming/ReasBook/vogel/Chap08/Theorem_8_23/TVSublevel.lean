/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReasLib.Analysis.InverseProblems.TVSublevel

/-!
# Bounds for total-variation least-squares sublevels

A mean-value Poincaré inequality controls the zero-mean part. The residual and the
condition that `K` detects the constant one control the scalar mean, yielding an
eventual `L¹` bound. Boundedness alone would fail on disconnected domains.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/- vogel | Chap08.Theorem_8_23 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_23.TVSublevel
Source: optpku/ReasBook@af770e90ea20dc31b794cb6da9b2ccec9c34d929. -/
#check (@_root_.VariationalRegularization.eventually_norm_l1_le_of_tvSublevel :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h_poincare : HasLpTVPoincare Ω p)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (hK_one : K (MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)) ≠ 0)
    (B : EReal)
    (hB : B < ⊤)
    (u : ℕ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (huB :
      ∀ᶠ n in Filter.atTop,
        tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K g α (u n) ≤ B),
    ∃ M : ℝ, ∀ᶠ n in Filter.atTop,
      ‖MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) (u n)‖ ≤ M)

#check (@_root_.VariationalRegularization.weighted_tv_le_of_tvSublevel :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    {B : EReal}
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hObj :
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α f ≤ B),
    (α : EReal) * totalVariation
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) f) ≤ B)

#check (@_root_.VariationalRegularization.residual_sq_half_le_of_tvSublevel :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    {B : EReal}
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hObj :
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α f ≤ B),
    ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) ≤ B)

#check (@_root_.VariationalRegularization.tv_le_of_tvSublevel_lt_top :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (B : EReal)
    (hB : B < ⊤)
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hObj :
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α f ≤ B),
    totalVariation
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) f) ≤ (B / (α : EReal)).toReal)

end VariationalRegularization
