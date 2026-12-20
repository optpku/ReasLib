/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Pointwise multiplication of homotopies

For continuous maps into a space with continuous multiplication, taking
pointwise products respects homotopy in both factors. Multiplying two
homotopies at the same time and source point gives a homotopy between
the products of their initial maps and the products of their final maps.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 1, Section 8.
-/

public section

open scoped ContinuousMap

namespace ContinuousMap.Homotopic

/-- Pointwise multiplication of continuous maps into a space with continuous multiplication
preserves homotopy in both factors. -/
theorem mul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Mul Y] [ContinuousMul Y]
    {f₀ f₁ g₀ g₁ : C(X, Y)} (hf : f₀.Homotopic f₁) (hg : g₀.Homotopic g₁) :
    (f₀ * g₀).Homotopic (f₁ * g₁) := by
  rcases hf with ⟨F⟩
  rcases hg with ⟨G⟩
  exact ⟨{
    toFun := fun x ↦ F x * G x
    continuous_toFun := (map_continuous F).mul (map_continuous G)
    map_zero_left := fun x ↦ by rw [F.apply_zero, G.apply_zero, ContinuousMap.mul_apply]
    map_one_left := fun x ↦ by rw [F.apply_one, G.apply_one, ContinuousMap.mul_apply] }⟩

end ContinuousMap.Homotopic
