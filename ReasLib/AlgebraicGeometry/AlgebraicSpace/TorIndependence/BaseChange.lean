/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.TorIndependence

/-!
# Tor independence and base change of algebraic spaces

This module collects commutative squares, fibre products, and flat morphisms
for use in base-change arguments. It re-exports Tor independence of algebraic
spaces over a common base, expressed through the étale local rings at
compatible geometric points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.TorIndependentOver

end AlgebraicGeometry.AlgebraicSpace.TorIndependentOver
