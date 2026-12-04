/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Descent
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection
public import ReasLib.RingTheory.CohenMacaulay.Ring

/-!
# Imports for Gysin maps and fundamental classes

This module re-exports Gysin descent and the factorization condition
`HasGysinMap`, which asks for an immersion followed by a smooth morphism over
the base. It also re-exports the local complete intersection and
Cohen–Macaulay ring modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
