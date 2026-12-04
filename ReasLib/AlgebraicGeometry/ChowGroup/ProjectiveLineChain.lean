/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.FunctionField

/-!
# Imports for projective-line chains and Chow groups

This module collects prerequisites for studying chains of projective lines in a scheme
over a field. It re-exports rational equivalence and fixed-degree Chow groups together
with the function-field imports for the projective line.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLineChain

variable (k : Type u) [Field k] {X : Scheme.{u}}
variable (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
variable (components : ℕ → (ProjectiveLine.scheme k ⟶ X))

end AlgebraicGeometry.ProjectiveLineChain
