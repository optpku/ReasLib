/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyUnramified.Lifting
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Formal étaleness and lifting against thickenings

This module brings together formal étaleness, formal unramifiedness, and
thickenings of schemes with the categorical language of lifting in commutative
squares. The thickening API includes first-order thickenings, closed immersions
whose defining ideal sheaf has square zero.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.FormallyEtale

end AlgebraicGeometry.FormallyEtale
