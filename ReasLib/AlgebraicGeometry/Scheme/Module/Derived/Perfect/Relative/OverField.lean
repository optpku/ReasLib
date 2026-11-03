/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.OverField

@[expose] public section

/-!
# Relative perfectness over a field

This file characterizes relative perfectness for derived modules on schemes of finite
presentation over a field.
-/

open CategoryTheory DerivedCategory.TStructure

universe u

namespace AlgebraicGeometry.SchemeOverField

open RingedSpace RingedSpace.ModuleDerived

end AlgebraicGeometry.SchemeOverField
