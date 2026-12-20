/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Applications.Tikhonov.Functional
public import ReasLib.Order.Minimizer
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Quadratic Tikhonov minimization

For continuous linear operators on real inner product spaces, the
quadratic Tikhonov functional adds the penalty `α ⟪L f, f⟫` to half the
squared residual `‖K f - g‖²`. The solution set on a prescribed feasible
set consists of the feasible points that attain the minimum of this
specialization of the generalized functional.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 2.
-/

public section

noncomputable section

universe u v

namespace ContinuousLinearMap

variable {H₁ : Type u} {H₂ : Type v}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The quadratic Tikhonov functional sends `f` to half the squared residual
`‖K f - g‖ ^ 2 / 2` plus the penalty `inner ℝ (L f) f` weighted by `α`. -/
@[expose] def tikhonovFunctional
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (g : H₂) (α : ℝ) : H₁ → ℝ :=
  K.generalizedTikhonovFunctional g
    (fun p : H₂ × H₂ ↦ ‖p.1 - p.2‖ ^ 2 / 2)
    (fun f ↦ inner ℝ (L f) f)
    α

/-- `ContinuousLinearMap.tikhonovFunctional` is the specialization of
`ContinuousLinearMap.generalizedTikhonovFunctional` with quadratic discrepancy
`(x, y) ↦ ‖x - y‖ ^ 2 / 2` and penalty `f ↦ inner ℝ (L f) f`. -/
theorem tikhonovFunctional_eq_generalizedTikhonovFunctional
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (g : H₂) (α : ℝ) :
    K.tikhonovFunctional L g α =
      K.generalizedTikhonovFunctional g
        (fun p : H₂ × H₂ ↦ ‖p.1 - p.2‖ ^ 2 / 2)
        (fun f ↦ inner ℝ (L f) f)
        α := by
  -- Unfold the specialized objective; it is defined by this generalized functional.
  rfl

/-- The value of the quadratic Tikhonov functional is half the squared residual
plus the weighted quadratic penalty. -/
theorem tikhonovFunctional_def
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (g : H₂) (α : ℝ) (f : H₁) :
    K.tikhonovFunctional L g α f = ‖K f - g‖ ^ 2 / 2 + α * inner ℝ (L f) f := by
  -- Reduce the quadratic objective to the defining formula of the generalized objective.
  simpa [tikhonovFunctional] using
    K.generalizedTikhonovFunctional_def g
      (fun p : H₂ × H₂ ↦ ‖p.1 - p.2‖ ^ 2 / 2)
      (fun f ↦ inner ℝ (L f) f)
      α f

/-- A feasible point `f ∈ C` is a Tikhonov minimizer when its quadratic
Tikhonov functional value is minimal over `C`. -/
@[expose] def IsTikhonovMinimizer
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (C : Set H₁) (g : H₂) (α : ℝ)
    (f : H₁) : Prop :=
  f ∈ C ∧ IsMinOn (K.tikhonovFunctional L g α) C f

/-- The set of feasible points attaining the minimum of the quadratic Tikhonov
functional on `C`. -/
@[expose] def tikhonovMinimizers
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (C : Set H₁) (g : H₂) (α : ℝ) : Set H₁ :=
  constrained_problem_solutions (K.tikhonovFunctional L g α) C

namespace IsTikhonovMinimizer

/-- Constructs a Tikhonov minimizer from admissibility and minimality on `C`. -/
theorem ofMemAndIsMinOn
    {K : H₁ →L[ℝ] H₂} {L : H₁ →L[ℝ] H₁} {C : Set H₁} {g : H₂} {α : ℝ}
    {f : H₁} (hf_mem : f ∈ C)
    (hf_isMinOn : IsMinOn (K.tikhonovFunctional L g α) C f) :
    K.IsTikhonovMinimizer L C g α f := by
  -- The minimizer predicate is exactly admissibility together with minimality.
  exact ⟨hf_mem, hf_isMinOn⟩

/-- A Tikhonov minimizer is admissible. -/
theorem mem
    {K : H₁ →L[ℝ] H₂} {L : H₁ →L[ℝ] H₁} {C : Set H₁} {g : H₂} {α : ℝ}
    {f : H₁} (hf : K.IsTikhonovMinimizer L C g α f) :
    f ∈ C := by
  -- Project the admissibility component from the conjunction.
  exact hf.1

/-- A Tikhonov minimizer minimizes the Tikhonov functional on the constraint set. -/
theorem isMinOn
    {K : H₁ →L[ℝ] H₂} {L : H₁ →L[ℝ] H₁} {C : Set H₁} {g : H₂} {α : ℝ}
    {f : H₁} (hf : K.IsTikhonovMinimizer L C g α f) :
    IsMinOn (K.tikhonovFunctional L g α) C f := by
  -- Project the minimality component from the conjunction.
  exact hf.2

end IsTikhonovMinimizer

/-- The quadratic Tikhonov solution set consists exactly of the points satisfying
the Tikhonov minimizer predicate. -/
@[simp] theorem mem_tikhonovMinimizers_iff
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (C : Set H₁) (g : H₂) (α : ℝ) (f : H₁) :
    f ∈ K.tikhonovMinimizers L C g α ↔ K.IsTikhonovMinimizer L C g α f :=
  Iff.rfl

/-- A point belongs to the quadratic Tikhonov solution set if and only if it is
feasible and minimizes the objective on `C`. -/
theorem mem_tikhonovMinimizers_iff_mem_and_isMinOn
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (C : Set H₁) (g : H₂) (α : ℝ) (f : H₁) :
    f ∈ K.tikhonovMinimizers L C g α ↔ f ∈ C ∧ IsMinOn (K.tikhonovFunctional L g α) C f :=
  mem_constrained_problem_solutions_iff

/-- The Tikhonov minimizer predicate is equivalent to feasibility and minimality
of the quadratic objective on `C`. -/
theorem isTikhonovMinimizer_iff
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (C : Set H₁) (g : H₂) (α : ℝ)
    (f : H₁) :
    K.IsTikhonovMinimizer L C g α f ↔
      f ∈ C ∧ IsMinOn (K.tikhonovFunctional L g α) C f := by
  -- Expose the predicate alias; the statement is definitionally the same conjunction.
  rfl

end ContinuousLinearMap
