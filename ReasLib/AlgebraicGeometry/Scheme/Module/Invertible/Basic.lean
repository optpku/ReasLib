/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic invertible scheme modules

This leaf specializes the standard tensor-invertible-object property to the
canonical monoidal category of modules on a scheme.  Generic monoidal
mathematics continues to use `MonoidalCategory.isInvertibleObject` directly;
scheme-facing clients never choose a second tensor structure.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

namespace Invertible

end Invertible

namespace Invertible

end Invertible

end AlgebraicGeometry.Scheme.Modules
