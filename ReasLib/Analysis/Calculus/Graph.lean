/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Graphs of real-valued functions

`graphOfFunction` represents the graph of a function on real tuples by
appending the function value as the last coordinate. The vertical line test
characterizes graphs of functions defined on all of ℝ as subsets of the
plane that meet every vertical line in exactly one point.
-/

@[expose] public section
namespace ReasLib

/-- The graph of a function from `Fin n → ℝ` to `ℝ`, represented by appending its value as the final coordinate. -/
def graphOfFunction {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  Set.range (fun x => Fin.snoc x (f x))

/-- A subset of `ℝ × ℝ` is a graph exactly when each first coordinate has a unique second coordinate. -/
theorem verticalLineTest (S : Set (ℝ × ℝ)) :
    (∃ f : ℝ → ℝ, S = Set.range (fun x => (x, f x))) ↔
      ∀ x : ℝ, ∃! y : ℝ, (x, y) ∈ S := by
  constructor
  · rintro ⟨f, rfl⟩ x
    refine ⟨f x, ⟨x, rfl⟩, ?_⟩
    intro y hy
    rcases hy with ⟨x', hx'⟩
    have hx : x' = x := by
      simpa using congrArg Prod.fst hx'
    have hy' : f x' = y := by
      simpa using congrArg Prod.snd hx'
    simpa [hx] using hy'.symm
  · intro h
    classical
    let f : ℝ → ℝ := fun x => Classical.choose (ExistsUnique.exists (h x))
    have hf_mem : ∀ x : ℝ, (x, f x) ∈ S := by
      intro x
      exact Classical.choose_spec (ExistsUnique.exists (h x))
    have hf_unique : ∀ x y : ℝ, (x, y) ∈ S → y = f x := by
      intro x y hy
      exact (h x).unique hy (hf_mem x)
    refine ⟨f, Set.ext ?_⟩
    intro p
    constructor
    · rcases p with ⟨x, y⟩
      intro hxy
      refine ⟨x, ?_⟩
      dsimp [f]
      exact Prod.ext rfl (hf_unique x y hxy).symm
    · intro hp
      rcases hp with ⟨x, hx⟩
      rw [← hx]
      exact hf_mem x

end ReasLib
