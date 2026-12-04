/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative
import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality.Perfect

/-!
# Imports for uniqueness in relative duality

This module reexports the relative dualizing imports and uses a separate
dependency for the comparison of derived tensor product and internal Hom
under perfectness hypotheses.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

open scoped TensorProduct

namespace CategoryTheory.DerivedCategory.IsRelativeDualizingComplex

end CategoryTheory.DerivedCategory.IsRelativeDualizingComplex
