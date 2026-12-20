/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Distribution.DivergencePairing.Basic

/-!
# Penalized dual approximations to total variation

On an open Euclidean domain, these approximations take the extended-real
supremum of penalized signed divergence integrals against admissible test fields.
The square-root and quadratic penalties give the smooth-norm and Huber approximations.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The nonsmooth dual approximation to total variation on `L¹(Ω)` with dual
penalty `φStar` is the extended-real supremum over admissible test fields of
the real integral of the negative divergence pairing integrand minus the penalty. -/
@[expose]
def approximateTotalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (φStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) : EReal :=
  sSup (Set.range fun v : AdmissibleTestField Ω ↦
    (((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
          ∂domainMeasure Ω) : ℝ) : EReal))

/-- The dual approximation `approximateTotalVariation φStar f` equals the
extended-real supremum of the penalized divergence integrals. -/
theorem approximateTotalVariation_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (φStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    approximateTotalVariation φStar f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
              ∂domainMeasure Ω) : ℝ) : EReal)) := rfl

/-- The smooth-norm approximation to total variation uses the square-root dual
penalty `y ↦ (-β) * Real.sqrt (1 - ‖y‖ ^ 2)`. -/
@[expose]
def smoothNormApproxTotalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (β : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) : EReal :=
  approximateTotalVariation
    (fun y ↦ (-β) * Real.sqrt (1 - ‖y‖ ^ 2)) f

namespace Approximation

/-- Scoped notation for the smooth-norm approximation to total variation. -/
scoped notation "J_β" => smoothNormApproxTotalVariation

end Approximation

open scoped VariationalRegularization.Approximation

/-- The smooth-norm approximation is the supremum of the admissible-field
integrals with the square-root term added to the negative divergence pairing integrand. -/
theorem smoothNormApproxTotalVariation_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (β : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    J_β β f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (((∫ x, (-(f x)) * admissibleDivergence v x +
                β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
              ∂domainMeasure Ω) : ℝ) : EReal)) := by
  simp only [smoothNormApproxTotalVariation, approximateTotalVariation, sub_eq_add_neg,
    neg_mul, neg_neg]

/-- The smooth-norm approximation is the dual approximation with the square-root penalty. -/
theorem smoothNormApproxTotalVariation_eq_approximateTotalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (β : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    J_β β f =
      approximateTotalVariation
        (fun y ↦ (-β) * Real.sqrt (1 - ‖y‖ ^ 2)) f := rfl

/-- The Huber approximation to total variation uses the quadratic dual penalty `y ↦ (ε / 2) * ‖y‖ ^ 2`. -/
@[expose]
def huberApproxTotalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) : EReal :=
  approximateTotalVariation
    (fun y ↦ (ε / 2) * ‖y‖ ^ 2) f

namespace Approximation

/-- Scoped notation for the Huber approximation to total variation. -/
scoped notation "J_ε" => huberApproxTotalVariation

end Approximation

/-- The Huber approximation is the supremum of the admissible-field integrals
with the quadratic penalty subtracted from the negative divergence pairing integrand. -/
theorem huberApproxTotalVariation_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    J_ε ε f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (((∫ x, (-(f x)) * admissibleDivergence v x -
                (ε / 2) * ‖v.toTestFunction x‖ ^ 2
              ∂domainMeasure Ω) : ℝ) : EReal)) := rfl

/-- The Huber approximation is the dual approximation with the quadratic penalty. -/
theorem huberApproxTotalVariation_eq_approximateTotalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    J_ε ε f =
      approximateTotalVariation
        (fun y ↦ (ε / 2) * ‖y‖ ^ 2) f := rfl

end VariationalRegularization
