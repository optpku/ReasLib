/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.RingTheory.Gorenstein.InjectiveDimension

/-!
# The regular module and dualizing complexes

This module re-exports the intrinsic dualizing complex predicate, the
degree-zero embedding of modules, and the Gorenstein ring and Krull
dimension setup. These imports let one ask when the ring, viewed as a module
over itself in degree zero, is a dualizing complex.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizing

end CategoryTheory.DerivedCategory.IsDualizing
