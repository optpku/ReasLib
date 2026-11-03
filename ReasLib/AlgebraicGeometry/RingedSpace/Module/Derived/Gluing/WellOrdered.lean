/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace
public import ReasLib.CategoryTheory.DerivedCategory.Ext
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived gluing along a well-ordered open cover

The indexed owner deliberately does not quotient by the range of the open family: the same open
may occur at several indices, carrying different specified comparison data.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DerivedExt

noncomputable section

universe u v

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.WellOrdered

open OpenSubspace.Restriction

variable {X : RingedSpace.{u}} {E : Type v}
  [LinearOrder E] [SuccOrder E] [WellFoundedLT E]

namespace System

variable {W : E → Opens X.carrier}

end System

end AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.WellOrdered

end
