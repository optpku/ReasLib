/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.RingTheory.CohenMacaulay.Module.Locus

/-!
# Dualizing complexes and the Cohen–Macaulay locus of a module

This module re-exports the dualizing complex predicate and
`Module.cohenMacaulayLocus`. The latter is the set of primes at which the
localized module is zero or Cohen–Macaulay over the corresponding local ring.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
