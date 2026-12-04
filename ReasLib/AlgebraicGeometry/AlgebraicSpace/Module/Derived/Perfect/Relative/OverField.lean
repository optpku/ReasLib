/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.OverField
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Category

/-!
# Relatively perfect complexes over a field

This module re-exports the theory of relatively perfect derived modules on algebraic
spaces together with the modules for flatness over a field, morphisms of finite
presentation, and coherent module sheaves on the small étale presentation site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open DerivedCategory.TStructure

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived.OverField

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived.OverField
