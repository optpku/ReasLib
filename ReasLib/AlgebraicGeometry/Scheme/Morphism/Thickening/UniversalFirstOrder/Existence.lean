/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Universal first-order thickenings and formal unramifiedness

This module re-exports universal first-order thickenings over a base scheme and
Mathlib's theory of formally unramified morphisms. The universal property extends
a prescribed map on the closed part of a first-order thickening uniquely to a
morphism of thickenings over the base.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.FormallyUnramified

end AlgebraicGeometry.FormallyUnramified
