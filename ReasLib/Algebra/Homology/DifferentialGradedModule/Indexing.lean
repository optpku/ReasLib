/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Transport

/-!
# Indexing Operations for Differential Graded Modules

The small cast and index-normalization API is separated from the module
structure so constructions such as shifts and Hom complexes can depend on it
without importing a larger implementation file.
-/

@[expose] public section

noncomputable section

universe u v

variable {R : Type u} [CommRing R]

namespace DifferentialGradedModule

end DifferentialGradedModule
