/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalPoint
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.HodgeCup

/-!
# Gysin imports for rational points

This module brings together rational points of schemes over a field, viewed as
sections of the structure morphism, and the imports for Gysin maps and cup
products in Hodge cohomology.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SchemeOverField.RationalPoint

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Gysin

end AlgebraicGeometry.Scheme.DeRham.Gysin

end
