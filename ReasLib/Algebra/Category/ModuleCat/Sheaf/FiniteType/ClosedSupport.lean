/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType.Neighborhood
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Support
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed support of finite-type module sheaves

Finite type is a property of a module sheaf over a commutative-ring sheaf, so closedness of its
support is owned at that level rather than by bundled ringed spaces.
-/

@[expose] public section

open TopCat TopologicalSpace

universe u

namespace SheafOfModules.IsFiniteType

variable {X : TopCat.{u}} {𝒪 : X.Sheaf CommRingCat.{u}}

end SheafOfModules.IsFiniteType
