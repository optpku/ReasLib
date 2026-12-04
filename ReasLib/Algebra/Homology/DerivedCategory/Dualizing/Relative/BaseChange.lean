/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.Algebra.Category.ModuleCat.Tor.BaseChange
public import ReasLib.RingTheory.Algebra.TensorProduct.FinitePresentation
public import ReasLib.RingTheory.Algebra.TensorProduct.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative

/-!
# Base change for relative dualizing complexes

This module re-exports the relative dualizing complex setup and the flat
base-change comparison for Tor over tensor-product algebras. It also exposes
linearity of derived categories and the tensor-product APIs for flatness and
finite presentation.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ModuleCat.Tor.Flat.BaseChange
open scoped TensorProduct Algebra.TensorProduct.Right

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

namespace IsRelativeDualizingComplex

end IsRelativeDualizingComplex

end CategoryTheory.DerivedCategory
