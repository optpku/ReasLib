/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Principal.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.OverField.ClosedPoints

/-!
# Principal divisors and closed points over a field

This module gathers principal Weil divisors, proper morphisms, and
function-field norms. It also reexports the closed-point interface for
schemes locally of finite type over a field, where closed points have
finite-dimensional residue fields over the base field.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

end AlgebraicGeometry.AlgebraicCycle

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
