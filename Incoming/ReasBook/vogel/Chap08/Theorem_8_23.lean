/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

import ReasLib.Analysis.InverseProblems.TVApproximation

open VariationalRegularization

/- vogel | Chap08.Theorem_8_23 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_23

thm_8_23. The two clauses give strong Lᵖ convergence to the fixed unique exact
TV least-squares minimizer on C as the smooth-norm or Huber parameter tends to
zero from above. The regularization weight is positive, Ω is bounded and has
bounded BV extension, 1 ≤ p < d/(d - 1), K is nonzero on the constant one,
and the mean-value TV Poincaré inequality holds. The perturbed minimizers
are arbitrary selections on the positive parameters.

(1) Smooth-norm approximation with parameter β.
-/
#check (_root_.VariationalRegularization.tendsto_smoothNormApprox_tvMinimizers :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (_hd : 1 ≤ d)
    (_hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (_hp_lt : p < ((d : ENNReal) / ((d - 1 : ℕ) : ENNReal)))
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (_hC_closed : IsClosed C)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ) (_hα : 0 < α)
    (_hK_one : K (MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)) ≠ 0)
    (_h_poincare : HasLpTVPoincare Ω p)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (fAlphaBeta : ℝ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (_h_tv_solution : IsTvRegularizedMinimizer C K g α fAlpha)
    (_h_tv_unique : IsUniqueTvRegularizedMinimizer C K g α fAlpha)
    (_h_beta_solution :
      ∀ β : ℝ, 0 < β →
        fAlphaBeta β ∈ C ∧
          IsMinOn
            (regularizedLeastSquaresPullback
              (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out)) K g α
              (smoothNormApproxTotalVariation β))
            C (fAlphaBeta β)),
    Filter.Tendsto fAlphaBeta (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds fAlpha))

/- thm_8_23 (2). Huber approximation with parameter ε. -/
#check (_root_.VariationalRegularization.tendsto_huberApprox_tvMinimizers :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (_hd : 1 ≤ d)
    (_hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (_hp_lt : p < ((d : ENNReal) / ((d - 1 : ℕ) : ENNReal)))
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (_hC_closed : IsClosed C)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ) (_hα : 0 < α)
    (_hK_one : K (MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)) ≠ 0)
    (_h_poincare : HasLpTVPoincare Ω p)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (fAlphaEpsilon : ℝ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (_h_tv_solution : IsTvRegularizedMinimizer C K g α fAlpha)
    (_h_tv_unique : IsUniqueTvRegularizedMinimizer C K g α fAlpha)
    (_h_epsilon_solution :
      ∀ ε : ℝ, 0 < ε →
        fAlphaEpsilon ε ∈ C ∧
          IsMinOn
            (regularizedLeastSquaresPullback
              (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
                (show (1 : ENNReal) ≤ p from Fact.out)) K g α
              (huberApproxTotalVariation ε))
            C (fAlphaEpsilon ε)),
    Filter.Tendsto fAlphaEpsilon (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds fAlpha))
