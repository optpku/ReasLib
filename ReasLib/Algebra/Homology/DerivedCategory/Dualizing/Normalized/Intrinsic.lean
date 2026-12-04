/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Intrinsic dualizing complexes and residue fields

This module re-exports the intrinsic predicate for dualizing complexes, the
derived coextension functor, and the degree-zero embedding of modules. It also
exposes residue fields of local rings, so the residue field can be used as a
degree-zero object when formulating normalization.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

end CategoryTheory.DerivedCategory
