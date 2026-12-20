/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Init

/-!
# Decision and computational problems

A decision problem assigns a Boolean answer and an encoding size to each
instance. A computational problem instead assigns a nonempty type of admissible
solutions with their own encoding sizes. A decision problem embeds into this
framework by taking the correct Boolean answers as solutions. The encoding size
of an instance paired with a solution is the sum of their sizes.
-/

@[expose] public section

/-- A decision problem consists of an instance type, an encoding-size function on instances, and
the correct Boolean answer for each instance. -/
structure DecisionProblem where
  Instance : Type
  encodingSize : Instance → Nat
  answer : Instance → Bool

/-- A computational problem consists of an instance type, an encoding-size function on instances,
a family of admissible solutions, an encoding size for each solution, and the assumption that each
instance admits at least one solution. -/
structure ComputationalProblem where
  Instance : Type
  encodingSize : Instance → Nat
  Solution : Instance → Type
  solutionEncodingSize : (i : Instance) → Solution i → Nat
  solutionExists : ∀ i : Instance, Nonempty (Solution i)

namespace DecisionProblem

/-- View a decision problem as a computational problem whose solutions are correct Boolean answers. -/
def toProblem (D : DecisionProblem) : ComputationalProblem where
  Instance := D.Instance
  encodingSize := D.encodingSize
  Solution := fun i ↦ { b : Bool // b = D.answer i }
  solutionEncodingSize := fun _ _ ↦ (1 : Nat)
  solutionExists := fun i ↦ ⟨⟨D.answer i, rfl⟩⟩

/-- Any solution of `D.toProblem` carries the correct Boolean answer for the underlying instance. -/
theorem toProblem_solution_value
    (D : DecisionProblem)
    (i : D.Instance)
    (s : D.toProblem.Solution i) :
    s.1 = D.answer i := by
  exact s.2

end DecisionProblem

namespace ComputationalProblem

/-- The type of an instance of `Q` paired with one of its solutions. -/
def solutionInput (Q : ComputationalProblem) : Type :=
  Sigma Q.Solution

/-- The encoding size of an instance of `Q` together with one of its solutions. -/
def solutionInputEncodingSize (Q : ComputationalProblem) : Q.solutionInput → Nat
  | ⟨i, s⟩ => Q.encodingSize i + Q.solutionEncodingSize i s

/-- Expanding `Q.solutionInputEncodingSize` on a concrete pair adds the instance size and the
solution size. -/
theorem solutionInputEncodingSize_mk
    (Q : ComputationalProblem)
    (i : Q.Instance)
    (s : Q.Solution i) :
    Q.solutionInputEncodingSize ⟨i, s⟩ = Q.encodingSize i + Q.solutionEncodingSize i s := by
  rfl

end ComputationalProblem
