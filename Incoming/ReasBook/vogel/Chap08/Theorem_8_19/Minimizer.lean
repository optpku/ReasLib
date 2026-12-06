/-
Authors: ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.InverseProblems.VariationalMinimizer
import ReasLib.Analysis.InnerProductSpace.NormSquare

/-!
# Constrained minimization of the Chapter 8 TV objective

The canonical results give uniqueness on convex constraints and unique
attainment on compact convex constraints with a finite-TV feasible point.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
  [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]

#check (_root_.VariationalRegularization.totalVariation_inclusion_lowerSemicontinuous :
    LowerSemicontinuous (fun f : MeasureTheory.Lp ℝ p (domainMeasure Ω) ↦
      totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) f)))

#check (_root_.VariationalRegularization.tvRegularizedLeastSquares_lowerSemicontinuous : ∀
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) {α : ℝ} (_hα : 0 < α),
    LowerSemicontinuous (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α))

#check (_root_.VariationalRegularization.tvRegularizedLeastSquares_nonneg : ∀
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) {α : ℝ} (_hα : 0 ≤ α)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)),
    0 ≤ tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α f)

#check (_root_.VariationalRegularization.totalVariation_ne_top_of_tvObjective_lt_top : ∀
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) {α : ℝ} (_hα : 0 < α)
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (_hf : tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α f < ⊤),
    totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) ≠ ⊤)

#check (_root_.VariationalRegularization.totalVariation_inclusion_coe_toReal : ∀ {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (_hf : totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) ≠ ⊤),
    ((totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f)).toReal : EReal) = totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f))

#check (_root_.VariationalRegularization.tvObjective_lt_top_of_totalVariation_lt_top : ∀
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ)
    {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (_hf : totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) < ⊤),
    tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α f < ⊤)

#check (_root_.VariationalRegularization.totalVariation_inclusion_midpoint_le : ∀ (x y : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (_hx : totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) x) ≠ ⊤) (_hy : totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) y) ≠ ⊤),
    totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ≤
      (((totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) x)).toReal + (totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) y)).toReal) / 2 : ℝ))

#check (_root_.InnerProductSpace.half_norm_sub_sq_midpoint : ∀
    (a b g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)),
    ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b - g‖ ^ 2 / 2 =
      (‖a - g‖ ^ 2 / 2 + ‖b - g‖ ^ 2 / 2) / 2 - ‖a - b‖ ^ 2 / 8)

#check (_root_.VariationalRegularization.tvMinimizers_eq_of_value_lt_top : ∀
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (_hC : Convex ℝ C)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (_hK : Function.Injective K) (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    {α : ℝ} (_hα : 0 < α) {x y : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (_hx : x ∈ C) (_hy : y ∈ C)
    (_hminx : IsMinOn (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α) C x)
    (_hminy : IsMinOn (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α) C y)
    (_hfinite : tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α x < ⊤),
    x = y)

#check (_root_.VariationalRegularization.tvMinimizers_eq_of_finiteTV_feasible : ∀
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (_hC : Convex ℝ C)
    (_hfinite : ∃ f ∈ C, totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) < ⊤)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (_hK : Function.Injective K) (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    {α : ℝ} (_hα : 0 < α) {x y : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (_hx : x ∈ C) (_hy : y ∈ C)
    (_hminx : IsMinOn (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α) C x)
    (_hminy : IsMinOn (tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α) C y),
    x = y)

/- vogel | Chap08.Theorem_8_19 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_19.Minimizer:
ReasBook, Computational Methods for Inverse Problems, compact-constraint formulation. -/
#check (_root_.VariationalRegularization.existsUnique_tvMinimizer_on_compact : ∀
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (_hC : IsCompact C)
    (_hconv : Convex ℝ C)
    (_hfinite : ∃ f ∈ C, totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) < ⊤)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ] MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (_hK : Function.Injective K) (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    {α : ℝ} (_hα : 0 < α),
    ∃! f, f ∈ C ∧ IsMinOn (fun f : MeasureTheory.Lp ℝ p (domainMeasure Ω) ↦
        ((‖K f - g‖ ^ 2 / 2 : ℝ) : EReal) +
          (α : EReal) * totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out) f)) C f)

end VariationalRegularization
