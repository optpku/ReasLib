/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Relative.AffineRestriction
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative.Homothety

/-!
# Uniqueness of relative dualizing complexes

This module re-exports the homothety interface for relative dualizing
complexes. Homothety compares the structure sheaf with the derived
endomorphisms of the complex by sending a local function to its scalar action.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDualizingComplex

end AlgebraicGeometry.Scheme.RelativeDualizingComplex
