/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteLength
public import ReasLib.Algebra.Module.MatlisDuality.Duality
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.BraidedClosed

/-!
# Imports for duality of finite-length modules

This module groups finite-length modules and the setting for Matlis duality
with normalized dualizing complexes. It also exports the embedding of modules
in the derived category and the right internal Hom API for braided monoidal
categories.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex
