/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.GysinAtInfinity
public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily.BaseChange

/-!
# Base change for projective-line families with an infinity divisor

This module brings together the infinity divisor and its affine complement
in a relative projective-line family, bivariant restriction, and the maps of
projective-line families induced by morphisms over the base. It also re-exports
the inclusion cut out by taking the inverse image of such a family in a
compactification.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
