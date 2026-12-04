/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Imports for splitting scheme modules

This module re-exports the theory of invertible sheaves of modules on schemes and the
finite biproducts in their categories of module sheaves. It also re-exports Mathlib's
construction of isomorphism classes of objects in a category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
