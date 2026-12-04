/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.RingTheory.Algebra.TensorProduct.Multiplication

/-!
# Imports for relative dualizing complexes

This module gathers finite presentation of algebras, relative perfect
complexes, derived internal Hom, and derived extension of scalars. It also
exports the algebra and module structures induced by multiplication from
an algebra's tensor square to the algebra itself.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

namespace IsRelativeDualizingComplex

end IsRelativeDualizingComplex

end CategoryTheory.DerivedCategory
