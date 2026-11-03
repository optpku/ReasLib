/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

/-!
# Zero cycles of sections

This file defines the cycle obtained by pushing the fundamental cycle of the zero scheme of a
section to the ambient scheme, both for absolute and relative dimension functions.
-/

@[expose] public section

open CategoryTheory Function
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Absolute

variable {Y : Scheme.{u}}

end Absolute

section Relative

variable {S Y : Scheme.{u}} (f : Y ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
variable (δ : S → ℤ) [IsDimensionFunction δ]

end Relative

end AlgebraicGeometry.Scheme.Modules
