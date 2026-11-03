/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle.Composition
public import ReasLib.AlgebraicGeometry.RelativeCycle.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Composition.ClosedSubscheme

/-!
# Composition of fundamental relative cycles

Fundamental relative cycles of composable flat morphisms compose to the
fundamental relative cycle of the composite, with relative dimensions added.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

open Scheme.Hom

namespace AlgebraicGeometry.RelativeCycle

end AlgebraicGeometry.RelativeCycle
