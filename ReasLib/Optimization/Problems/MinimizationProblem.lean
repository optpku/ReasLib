/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Basic

/-!
# Objectives and feasible sets

`ReasLib.MinimizationProblem` bundles an objective with its feasible set.
Function application evaluates the objective, and membership expresses
feasibility. The unconstrained constructor uses the entire decision space as
its feasible set.
-/

@[expose] public section

namespace ReasLib

/-- An objective together with the set of admissible decision variables. -/
structure MinimizationProblem (X V : Type*) where
  objective : X → V
  feasibleSet : Set X

namespace MinimizationProblem

variable {X V : Type*}

instance : CoeFun (MinimizationProblem X V) (fun _ ↦ X → V) where
  coe := objective

instance : Membership X (MinimizationProblem X V) where
  mem problem x := x ∈ problem.feasibleSet

/-- Every decision variable is admissible. -/
def IsUnconstrained (problem : MinimizationProblem X V) : Prop :=
  problem.feasibleSet = Set.univ

/-- Minimize an objective over its entire domain. -/
def unconstrained (f : X → V) : MinimizationProblem X V :=
  ⟨f, Set.univ⟩

@[simp] theorem unconstrained_apply (f : X → V) (x : X) :
    unconstrained f x = f x := rfl

theorem isUnconstrained_unconstrained (f : X → V) :
    (unconstrained f).IsUnconstrained := rfl

end MinimizationProblem
end ReasLib
