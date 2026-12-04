/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.Ext

/-!
# Depth and Ext in dualizing theory

This module re-exports the Ext setup for studying depth with dualizing
complexes. The exported ingredients include module depth and Krull dimension,
finite length, and derived Hom.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ENat

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex
