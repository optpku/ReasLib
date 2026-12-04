/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Uniqueness
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Invertible
public import ReasLib.RingTheory.Gorenstein.Ring
public import Mathlib.Topology.Basic

/-!
# Imports for dualizing complexes over Gorenstein rings

This module brings together the localization and uniqueness APIs for dualizing
complexes, invertibility under derived tensor product, and the Gorenstein
condition on a Noetherian ring.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.DerivedTensor.Right.Monoidal

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
