/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy

/-!
# The full subcategory of adequate modules

This module re-exports adequacy for module sheaves on standard scheme sites
and the construction of a full subcategory from an object property. In this
setting the objects are the adequate module sheaves, with morphisms inherited
from the ambient category of module sheaves.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

namespace Adeq

end Adeq

end SheafOfModules
