/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.TotalVariation.UniformConvergence

/-!
# Uniform convergence of total-variation approximations

The smooth-norm and Huber approximations converge uniformly to total variation
on every subset of real `L¹(Ω)` for a finite-measure open Euclidean domain `Ω`.
-/

public section

namespace VariationalRegularization

open scoped VariationalRegularization.Approximation

/- vogel | Chap08.Exercise_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Exercise_8_16
Exercise 8.16 (1). As `β → 0⁺`, the smooth-norm approximation `J_β`,
represented by `smoothNormApproxTotalVariation`, converges uniformly on `S`
toward `TV`, represented by `totalVariation`. The error scale is `β * Vol(Ω)`.
-/
#check (_root_.VariationalRegularization.smoothNormApproxTotalVariation_tendstoUniformlyOn :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))),
    TendstoUniformlyOn smoothNormApproxTotalVariation totalVariation
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) S)

/- The extended-distance reformulation of smooth-norm uniform convergence. -/
#check (_root_.VariationalRegularization.smoothNormApproxTotalVariation_tendstoUniformlyOn_edist :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) (δ : ENNReal),
    0 < δ →
      ∀ᶠ β in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ f, f ∈ S → edist (totalVariation f) (smoothNormApproxTotalVariation β f) < δ)

/-
Exercise 8.16 (2). As `ε → 0⁺`, the Huber approximation `J_ε`,
represented by `huberApproxTotalVariation`, converges uniformly on `S`
toward `TV`, represented by `totalVariation`. The error scale is `(ε / 2) * Vol(Ω)`.
-/
#check (_root_.VariationalRegularization.huberApproxTotalVariation_tendstoUniformlyOn :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))),
    TendstoUniformlyOn huberApproxTotalVariation totalVariation
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) S)

/- The extended-distance reformulation of Huber uniform convergence. -/
#check (_root_.VariationalRegularization.huberApproxTotalVariation_tendstoUniformlyOn_edist :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) (δ : ENNReal),
    0 < δ →
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ f, f ∈ S → edist (totalVariation f) (huberApproxTotalVariation ε f) < δ)

#check (_root_.VariationalRegularization.smoothNormApproxTotalVariation_orderBounds :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (β : ℝ) (_ : 0 < β) (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
    totalVariation f ≤ J_β β f ∧
      J_β β f ≤ totalVariation f + ((β * (domainMeasure Ω Set.univ).toReal : ℝ) : EReal))

#check (_root_.VariationalRegularization.huberApproxTotalVariation_orderBounds :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (ε : ℝ) (_ : 0 < ε) (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
    totalVariation f - (((ε / 2) * (domainMeasure Ω Set.univ).toReal : ℝ) : EReal) ≤ J_ε ε f ∧
      J_ε ε f ≤ totalVariation f)

namespace ApproximationUniformConvergence

variable {d : ℕ}

/-- On a finite-measure domain, the smooth-norm approximation with positive parameter `β`
lies between total variation and total variation plus `β * Vol(Ω)`. -/
lemma smoothNormApproxTotalVariation_orderBounds
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (β : ℝ)
    (hβ : 0 < β)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    totalVariation f ≤ J_β β f ∧
      J_β β f ≤ totalVariation f + (((β * (domainMeasure Ω Set.univ).toReal) : ℝ) : EReal) :=
  _root_.VariationalRegularization.smoothNormApproxTotalVariation_orderBounds β hβ f

/-- On a finite-measure domain, the Huber approximation with positive parameter `ε`
lies between total variation minus `(ε / 2) * Vol(Ω)` and total variation. -/
lemma huberApproxTotalVariation_orderBounds
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (ε : ℝ)
    (hε : 0 < ε)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    totalVariation f -
        (((((ε / 2) * (domainMeasure Ω Set.univ).toReal) : ℝ) : EReal)) ≤
      J_ε ε f ∧
      J_ε ε f ≤ totalVariation f :=
  _root_.VariationalRegularization.huberApproxTotalVariation_orderBounds ε hε f

end ApproximationUniformConvergence

end VariationalRegularization
