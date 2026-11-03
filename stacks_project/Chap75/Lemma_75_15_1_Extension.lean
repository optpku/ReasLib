/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Extension.Support
public import stacks_project.Chap67.Remark_67_12_5_Opens

/-!
# Extending maps from supported perfect complexes on open subspaces

On a quasi-compact quasi-separated algebraic space, a map from a perfect object of
`D(𝒪_W)` supported on the preimage of a closed subset whose complement immersion is
quasi-compact extends to a map from a globally perfect object supported on that closed
subset, so that the original object is a compatible retract of the restriction.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

