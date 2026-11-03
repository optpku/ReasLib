/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GlobalCohomology
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Cech.SpectralSequence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.LowerShriek

/-!
# The relative Čech spectral sequence for module sheaves

Module cohomology on the covering simplices is a module over the global sections
of the target structure sheaf through the canonical projection pullback maps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits FiberedCategoryOver.Groupoids
open scoped Bicategory Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
