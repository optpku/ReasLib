/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import ReasLib.Optimization.Problems.ADMM
public import ReasLib.Optimization.Proximal.QuadraticPerturbation
public import ReasLib.Order.Minimizer

/-!
# Problem assumptions for the alternating direction proximal multiplier method

`IsADPMMProblem` packages regularity of the two convex block objectives and
positive semidefiniteness of the proximal operators. It requires attainment
of the linearly perturbed proximal subproblems and a point satisfying the
coupling equality in the relative interiors of both effective domains. The
bundle also supplies nonemptiness of the primal solution set.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v w

variable {X : Type u} {Z : Type v} {Y : Type w}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The AD-PMM assumptions require proper, lower semicontinuous, convex block objectives,
symmetric positive-semidefinite proximal operators, attainment of every linearly perturbed
one-block proximal subproblem, feasible points in the intrinsic interiors of both effective
domains, and a nonempty primal optimal set. -/
class IsADPMMProblem
    (ρ : PosReal)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y)
    (G : X →ₗ[ℝ] X) (Q : Z →ₗ[ℝ] Z)
    (c : Y) : Prop
    extends IsADMMConvexObjectivePair h₁ h₂ where
  G_positive : LinearMap.IsPositive G
  Q_positive : LinearMap.IsPositive Q
  x_subproblem_argmin_nonempty (a : X) :
    (unconstrained_problem_solutions (adpmm_proximal_objective ρ h₁ A G a)).Nonempty
  z_subproblem_argmin_nonempty (b : Z) :
    (unconstrained_problem_solutions (adpmm_proximal_objective ρ h₂ B Q b)).Nonempty
  ri_qualification :
    ∃ xHat ∈ intrinsicInterior ℝ (effective_domain h₁),
      ∃ zHat ∈ intrinsicInterior ℝ (effective_domain h₂),
        A xHat + B zHat = c
  optimal_set_nonempty :
    (constrained_problem_solutions (admm_objective h₁ h₂) (admm_feasible_set A B c)).Nonempty


/-- Under the AD-PMM assumptions, the canonical primal optimal set is nonempty, expressed
as a `Fact` proposition. -/
theorem instFactOptimalSetNonemptyOfIsADPMMProblem
    {ρ : PosReal}
    {h₁ : X → EReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y}
    {G : X →ₗ[ℝ] X} {Q : Z →ₗ[ℝ] Z}
    {c : Y}
    [h : IsADPMMProblem ρ h₁ h₂ A B G Q c] :
    Fact ((constrained_problem_solutions (admm_objective h₁ h₂) (admm_feasible_set A B c)).Nonempty) :=
  ⟨h.optimal_set_nonempty⟩
