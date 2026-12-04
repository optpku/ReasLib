/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.ModuleLocus
public import ReasLib.RingTheory.CohenMacaulay.Locus

/-!
# Dualizing complexes and the Cohen–Macaulay locus of a ring

This module re-exports the dualizing complex setup and the Cohen–Macaulay
loci of modules and rings. The ring locus consists of primes at which the
local ring is Cohen–Macaulay as a module over itself.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
