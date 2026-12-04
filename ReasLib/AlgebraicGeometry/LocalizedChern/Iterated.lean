/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.IteratedIntersection
public import ReasLib.AlgebraicGeometry.BivariantClass.PushforwardComp
public import ReasLib.AlgebraicGeometry.LocalizedChern.Deformation
public import ReasLib.AlgebraicGeometry.LocalizedChern.Definedness
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily.BaseChange

/-!
# Iterated intersections for localized Chern classes

This module re-exports the scheme and bivariant settings for iterated
intersections, including the total degree of an ordered nonempty family.
It gathers bivariant composition and proper pushforward with the deformation
and definedness interfaces for localized Chern classes. The exports also
cover derived pullback and base change of the relative projective-line family.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open BivariantClass BivariantClass.IteratedIntersection Scheme.IteratedIntersection ChernClass.Derived

end AlgebraicGeometry.LocalizedChern
