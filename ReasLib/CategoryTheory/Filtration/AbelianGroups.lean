/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Field.Defs
public import ReasLib.Algebra.Category.FGTorsionFreeModuleCat.Basic
public import ReasLib.CategoryTheory.Filtration.Preabelian
public import ReasLib.CategoryTheory.Filtration.Preadditive

/-!
# Imports for filtered abelian groups

This module re-exports the abelian category structure on abelian groups, the basic
definitions for fields, and the category of finitely generated torsion-free modules over
a commutative ring. It also re-exports the preadditive and preabelian constructions for
filtered objects, including addition of filtration-preserving maps, biproducts, kernels,
and cokernels.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.DecreasingFilteredObject

end CategoryTheory.DecreasingFilteredObject
