/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection

/-!
# Koszul morphisms at a point

This module defines the pointwise geometric factorization condition for a scheme morphism to be
Koszul and relates its pointwise form to the established local-complete-intersection property.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

namespace KoszulAt

end KoszulAt
end Scheme.Hom

namespace LocallyOfType

variable {X S : Scheme.{u}} (f : X ⟶ S)

end LocallyOfType
end AlgebraicGeometry
