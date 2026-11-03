/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.FiniteProjective
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace ComplexShape
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Remark 75.25.2. A single bounded finite-projective complex computes derived global
sections of the ordinary base-changed module, functorially in the base algebra. -/

