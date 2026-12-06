/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Distribution.TotalVariation.Basic
public import ReasLib.Analysis.Distribution.TotalVariation.Dual

namespace VariationalRegularization

open scoped VariationalRegularization.Approximation

/- Definition 8.4-extra-2 (1). The nonsmooth dual approximation `(8.76)` of the
total-variation functional on `L¹(Ω)` with explicit dual penalty `φStar`. -/
/- vogel | Chap08.Definition_8_4_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Definition_8_4_1.Approximation -/
#check (_root_.VariationalRegularization.approximateTotalVariation :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    (EuclideanSpace ℝ (Fin d) → ℝ) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal)

/- The defining supremum formula for `approximateTotalVariation`. -/
#check (_root_.VariationalRegularization.approximateTotalVariation_def :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (φStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
    approximateTotalVariation φStar f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
              ∂domainMeasure Ω) : ℝ) : EReal)))

/- Definition 8.4-extra-2 (2). The smooth-norm approximation `(8.77)` of total
variation motivated by Example 8.5. -/
#check (_root_.VariationalRegularization.smoothNormApproxTotalVariation :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    ℝ → MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal)

/- Scoped notation for the Chapter 8 smooth-norm approximation `J_β`. -/
/- The defining supremum formula for the Chapter 8 smooth approximation `J_β`. -/
#check (_root_.VariationalRegularization.smoothNormApproxTotalVariation_def :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (β : ℝ) (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
    J_β β f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (((∫ x, (-(f x)) * admissibleDivergence v x +
                β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
              ∂domainMeasure Ω) : ℝ) : EReal)))

/- `J_β` is the `(8.76)` owner specialized to the Example 8.5 dual term. -/
#check (_root_.VariationalRegularization.smoothNormApproxTotalVariation_eq_approximateTotalVariation :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (β : ℝ) (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
    J_β β f =
      approximateTotalVariation (fun y ↦ (-β) * Real.sqrt (1 - ‖y‖ ^ 2)) f)

/- Definition 8.4-extra-2 (3). The Huber approximation `(8.78)` of total
variation motivated by Example 8.6. -/
#check (_root_.VariationalRegularization.huberApproxTotalVariation :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    ℝ → MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal)

/- Scoped notation for the Chapter 8 Huber approximation `J_ε`. -/
/- The defining supremum formula for the Chapter 8 Huber approximation `J_ε`. -/
#check (_root_.VariationalRegularization.huberApproxTotalVariation_def :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ) (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
    J_ε ε f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (((∫ x, (-(f x)) * admissibleDivergence v x -
                (ε / 2) * ‖v.toTestFunction x‖ ^ 2
              ∂domainMeasure Ω) : ℝ) : EReal)))

/- `J_ε` is the `(8.76)` owner specialized to the Example 8.6 dual term. -/
#check (_root_.VariationalRegularization.huberApproxTotalVariation_eq_approximateTotalVariation :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ) (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
    J_ε ε f =
      approximateTotalVariation (fun y ↦ (ε / 2) * ‖y‖ ^ 2) f)

end VariationalRegularization
