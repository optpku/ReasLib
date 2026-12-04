/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FiberEulerCharacteristic.Pullback

/-!
# Fiber Euler characteristics and constant rank

This module re-exports the pullback module for fiber Euler characteristics,
which brings together fiber Betti numbers and their alternating sums.
These invariants express the rank of a perfect complex in terms of the
cohomology of its derived fibers.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

namespace IsConstantRank

end IsConstantRank

end AlgebraicGeometry.Scheme.ModuleDerived
