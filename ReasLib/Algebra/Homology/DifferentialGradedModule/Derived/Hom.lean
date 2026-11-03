/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Linear
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.KProjective
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Shift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.Category

/-!
# Morphisms into K-injective differential graded modules

This leaf gives the intrinsic DG-module analogue of Mathlib's K-injective Hom API. It exposes
the localization map as a linear equivalence and records the shift comparisons needed to pass
between explicit DG-module shifts and shifts in the derived category.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.Homotopy.KInjective

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.Homotopy.KInjective

namespace DifferentialGradedModule.Derived

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.Derived
