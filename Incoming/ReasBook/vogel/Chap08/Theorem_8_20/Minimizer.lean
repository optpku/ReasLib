/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.VariationalMinimizer

/-!
# Constrained TV-regularized minimizers in Chapter 8

The two characterizations use the finite-measure least-squares objective with
distributional total variation evaluated at the canonical `L¹` image.
-/

namespace VariationalRegularization

#check (@_root_.VariationalRegularization.isTvRegularizedMinimizer_iff :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)),
    IsTvRegularizedMinimizer C K datum α f ↔
      f ∈ C ∧ IsMinOn
        (tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K datum α) C f)

/- vogel | Chap08.Theorem_8_20 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_20.Minimizer
A specified point is the unique constrained minimizer of the Chapter 8
TV-regularized least-squares functional when it is feasible, minimizes the
functional on the constraint set, and every feasible minimizer equals it. -/
#check (@_root_.VariationalRegularization.isUniqueTvRegularizedMinimizer_iff :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (datum : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ)
    (fStar : MeasureTheory.Lp ℝ p (domainMeasure Ω)),
    IsUniqueTvRegularizedMinimizer C K datum α fStar ↔
      (fStar ∈ C ∧ IsMinOn
        (tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K datum α) C fStar) ∧
        ∀ f : MeasureTheory.Lp ℝ p (domainMeasure Ω),
          f ∈ C →
            IsMinOn
              (tvRegularizedLeastSquaresPullback
                (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                  (show (1 : ENNReal) ≤ p from Fact.out)) K datum α) C f →
              f = fStar)

end VariationalRegularization
