/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Calculus.GraphFlattening
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

public section

noncomputable section

open scoped BigOperators

namespace VariationalRegularization
namespace GraphFlattening

/-- A real continuous linear functional is the sum of its values on the standard
basis vectors weighted by the corresponding coordinates of the input. -/
lemma clm_apply_eq_sum_single {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    B v = ∑ j : Fin n, v j * B (EuclideanSpace.single j 1) := by
  simpa only [smul_eq_mul] using ContinuousLinearMap.apply_eq_sum_euclideanBasis B v

#check (_root_.VariationalRegularization.GraphFlattening.chart :
  ∀ {n : ℕ}, (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ →
    (EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin n) × ℝ)

#check (_root_.VariationalRegularization.GraphFlattening.field :
  ∀ {n : ℕ}, (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ →
    ((EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin n) × ℝ) →
    (EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin n) × ℝ)

#check (_root_.VariationalRegularization.GraphFlattening.contDiffAt_field :
  ∀ {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    {G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    {q : EuclideanSpace ℝ (Fin n) × ℝ},
    ContDiffAt ℝ 2 ψ q.1 → ContDiffAt ℝ 1 G (chart ψ σ q) →
    ContDiffAt ℝ 1 (field ψ σ G) q)

/- vogel | Chap08.Example_8_12 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Example_8_12.Boundary.FlattenedField
Vogel, Computational Methods for Inverse Problems (2002), Chapter 8, Example 8.12.
-/
#check (_root_.VariationalRegularization.GraphFlattening.divergence_eq :
  ∀ {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    {G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    {q : EuclideanSpace ℝ (Fin n) × ℝ},
    ContDiffAt ℝ 2 ψ q.1 → σ * σ = 1 →
    DifferentiableAt ℝ G (chart ψ σ q) →
    (∑ j : Fin n, (fderiv ℝ (field ψ σ G) q (EuclideanSpace.single j 1, 0)).1 j) +
        (fderiv ℝ (field ψ σ G) q (0, 1)).2 =
      (∑ j : Fin n, (fderiv ℝ G (chart ψ σ q) (EuclideanSpace.single j 1, 0)).1 j) +
        (fderiv ℝ G (chart ψ σ q) (0, 1)).2)

end GraphFlattening
end VariationalRegularization
