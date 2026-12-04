/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc

/-!
# Finite type and fpqc descent for modules on algebraic spaces

This module re-exports the theory of generators of module sheaves, pullback of modules
on the small étale site, and fpqc covering families of algebraic spaces. These imports
provide the setting for studying whether finite generation after pullback to the
members of an fpqc covering implies finite generation on the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.Modules
namespace IsFiniteType

end IsFiniteType
end AlgebraicGeometry.AlgebraicSpace.Modules
