/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Differentials

/-!
# Crystalline differentials for affine work

This module reexports the crystalline differentials interface. It brings
together crystalline derivations, sections of crystalline modules,
divided-power differentials on schemes and ideal subobjects.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Crystalline
open KaehlerDifferential.DeRham
open scoped AlgebraicGeometry RelativeDerivation

universe u

end
