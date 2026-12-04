/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.Object
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Pullback imports for crystalline objects

This module re-exports crystalline bases and divided-power thickenings
together with flat morphisms of schemes and categorical pullback squares.
The imports provide the objects and base-change hypotheses for studying
pullbacks of crystalline thickenings over a flat morphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Base

end AlgebraicGeometry.Scheme.Crystalline.Base
