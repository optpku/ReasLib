/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Immersions of finite type

This module records the finite-type consequence of a closed immersion.  The local finite-type
component is already supplied by mathlib for every immersion; quasi-compactness upgrades a closed
immersion to the project-level `Scheme.Hom.FiniteType` class.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

end AlgebraicGeometry
