/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.LiftingProperties.Basic
import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Affine

/-!
# Closed immersions and lifting properties

This module re-exports closed immersions of schemes and the categorical lifting
property. A closed immersion identifies its source with a closed subspace and
induces surjections on local rings at points of the source. The lifting property
asks for a diagonal filler in each commutative square with the specified left
and right morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsClosedImmersion

end AlgebraicGeometry.IsClosedImmersion
