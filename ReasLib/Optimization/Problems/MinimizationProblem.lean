module

public import Mathlib.Data.Set.Basic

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
