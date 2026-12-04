/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import ReasLib.AlgebraicGeometry.Morphisms.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Differentials

/-!
# Morphisms and thickenings

This module re-exports results comparing properties of morphisms of thickenings with those
of the underlying scheme maps, together with criteria for unramifiedness via the vanishing
of relative differentials. It also exports the theory of immersions, proper morphisms,
and quasi-finite morphisms.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Thickening.Hom

end AlgebraicGeometry.Thickening.Hom
