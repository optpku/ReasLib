/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.UniversallyInjective.Localization.Relative
public import ReasLib.RingTheory.Flatness.FiberBasis

/-!
# Fiber bases and localization at a base prime

This module re-exports the fiber-basis imports, which cover universal injectivity for
quotients, projectivity in the geometrically integral setting, and support for linear maps.
It also re-exports relative localization for universally injective maps. At a prime of the
base ring, a localized map is universally injective over the localized base ring if it
remains injective after tensoring with every module over that ring.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat

universe u v z

namespace Module

end Module
