/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Differentiability of extended-real-valued functions

A function from a real normed space to the extended reals is differentiable
at a point if it is finite on a neighborhood of that point and its
real-valued representative is differentiable there. Equivalently, at an
interior point of the finite domain, the representative has a Fréchet
derivative given by a continuous real linear functional.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extended-real-valued function is differentiable at a point when the point lies in the
interior of its finite domain and its real-valued representative is differentiable there. -/
def is_differentiable_at (f : E → EReal) (x : E) : Prop :=
  x ∈ interior (finite_domain f) ∧
    DifferentiableAt ℝ (fun y ↦ (f y).toReal) x

/-- An extended-real-valued function is differentiable at a point exactly when its real-valued
representative has a Fréchet derivative there and the point lies in the interior of its finite
domain. -/
theorem is_differentiable_at_iff_exists_hasFDerivAt {f : E → EReal} {x : E} :
    is_differentiable_at f x ↔
      ∃ g : StrongDual ℝ E,
        x ∈ interior (finite_domain f) ∧
          HasFDerivAt (fun y ↦ (f y).toReal) g x := by
  constructor
  · rintro ⟨hx, hdiff⟩
    rcases hdiff with ⟨g, hg⟩
    exact ⟨g, hx, hg⟩
  · rintro ⟨g, hx, hg⟩
    exact ⟨hx, ⟨g, hg⟩⟩

end
