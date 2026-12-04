/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Duality
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Equivalence
public import ReasLib.CategoryTheory.Monoidal.Invertible

/-!
# Imports for uniqueness of dualizing complexes

This module groups duality with a dualizing complex, the behavior of the
regular object under linear equivalences of derived categories, and tensor
invertibility. The invertibility API relates two-sided tensor inverses to
equivalences given by tensoring.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.DerivedTensor.Right.Monoidal
open scoped MonoidalCategory

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
