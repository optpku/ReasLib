/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Definedness
public import ReasLib.AlgebraicGeometry.LocalizedChern.Situation

/-!
# Definedness imports for localized Chern classes

This module re-exports the definedness interface for derived Chern classes
and the setup for localization along a closed center. The latter records
whether the restriction away from the center vanishes or satisfies a
pointwise rank bound.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocalizedChern.Situation

end AlgebraicGeometry.LocalizedChern.Situation
