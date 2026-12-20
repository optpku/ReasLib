/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.ULift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linear maps and equivalences across universe lifts

This leaf records the canonical transport of a linear map or linear equivalence through
independently chosen source and target `ULift`s.  It is independent of category-theoretic or
homological applications.
-/

@[expose] public section

noncomputable section

universe uR vM vN wM wN

namespace LinearMap

variable {R : Type uR} [Semiring R]
variable {M : Type vM} {N : Type vN}
variable [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Lift a linear map with independently chosen source and target universe levels. -/
@[stacks 0G1X "universe lift of a linear map"]
def ulift (f : M →ₗ[R] N) : ULift.{wM} M →ₗ[R] ULift.{wN} N :=
  (ULift.moduleEquiv (R := R) (M := N)).symm.toLinearMap.comp
    (f.comp (ULift.moduleEquiv (R := R) (M := M)).toLinearMap)

end LinearMap

namespace LinearEquiv

variable {R : Type uR} [Semiring R]
variable {M : Type vM} {N : Type vN}
variable [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Lift a linear equivalence with independently chosen source and target universe levels. -/
@[stacks 0G1X "universe lift of a linear equivalence"]
def ulift (e : M ≃ₗ[R] N) : ULift.{wM} M ≃ₗ[R] ULift.{wN} N :=
  (ULift.moduleEquiv (R := R) (M := M)).trans
    (e.trans (ULift.moduleEquiv (R := R) (M := N)).symm)

end LinearEquiv
