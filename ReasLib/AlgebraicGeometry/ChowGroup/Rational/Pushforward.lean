/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Rational

/-!
# Imports for rational Chow pushforward

This module re-exports the prerequisites for working with pushforward on Chow groups
with rational coefficients. Its public import brings together total Chow groups, which
assemble the integer degrees, and tensor products for extending scalars to `ℚ`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
