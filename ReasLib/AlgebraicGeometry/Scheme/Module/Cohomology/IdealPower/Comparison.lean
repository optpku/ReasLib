/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Filtration
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.ArtinRees
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism

/-!
# Ideal-power comparison for cohomology of complexes

This module packages the two shifted maps comparing the cohomology of the
termwise ideal-power subcomplexes with the ideal-power filtration on ambient
cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

namespace IdealPowerComplex

end IdealPowerComplex

namespace IdealPowerCohomology

open IdealPowerComplex

namespace Comparison

end Comparison

end IdealPowerCohomology

end AlgebraicGeometry.Scheme.Modules
