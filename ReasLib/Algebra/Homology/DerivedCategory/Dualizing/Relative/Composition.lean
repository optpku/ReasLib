/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Stability
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings

/-!
# Imports for relative duality under composition

This module brings together stability of flatness, the relative dualizing
imports, and the change-of-rings API for derived tensor products.
-/

@[expose] public section

open CategoryTheory
open scoped DerivedTensorChangeOfRings

noncomputable section

universe u

open scoped TensorProduct

namespace CategoryTheory.DerivedCategory.IsRelativeDualizingComplex

end CategoryTheory.DerivedCategory.IsRelativeDualizingComplex
