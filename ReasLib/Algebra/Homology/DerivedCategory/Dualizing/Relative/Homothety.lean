/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Unit.Closed

/-!
# Homothety for relative dualizing complexes

This module re-exports the relative dualizing complex setup and the comparison
between a closed presentation of derived Hom and its unit API. These imports
provide the setting for the homothety map from the ring to a complex's
derived endomorphisms, induced by scalar multiplication.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory.InternalHom.RHom

noncomputable section

universe u

open scoped TensorProduct

namespace CategoryTheory.DerivedCategory.IsRelativeDualizingComplex

end CategoryTheory.DerivedCategory.IsRelativeDualizingComplex
