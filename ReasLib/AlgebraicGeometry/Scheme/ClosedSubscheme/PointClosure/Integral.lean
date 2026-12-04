/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure

/-!
# Reduced point closures and underlying maps

This module re-exports the reduced induced subscheme on the closure of a point and
its canonical closed immersion into the ambient scheme. A scheme morphism induces
a morphism from the reduced closure of a point to the reduced closure of its image.
The module also re-exports the API for properties of underlying maps of scheme
morphisms.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PointClosure

end AlgebraicGeometry.Scheme.PointClosure
