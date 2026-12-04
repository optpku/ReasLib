/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Restriction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent

/-!
# Imports for quasi-coherent module restrictions

This module re-exports étale restriction of modules and local quasi-coherence
for modules on categories fibered in groupoids. It also brings into scope
quasi-coherent modules on algebraic spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver
