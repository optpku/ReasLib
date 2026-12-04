/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Relative cycles and thickenings

This module re-exports the relative cycle module for closed immersions alongside
the definitions of scheme thickenings. A thickening is a closed immersion
surjective on underlying points. The imports also cover finite-order
thickenings, defined by nilpotent ideal sheaves, and categories of thickenings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.RelativeCycle

end AlgebraicGeometry.RelativeCycle
