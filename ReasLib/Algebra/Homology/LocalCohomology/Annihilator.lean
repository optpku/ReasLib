/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.Algebra.Homology.LocalCohomology.Support
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.RingTheory.Flatness.LocallyFree

/-!
# Imports for local cohomology and annihilation by ideal powers

This module re-exports sections on an affine scheme supported on the vanishing
locus of an ideal, together with predicates for modules annihilated by a fixed
power of an ideal or by powers that may vary by element. It also re-exports
finite presentation and local freeness for modules.
-/

@[expose] public section

universe u

namespace localCohomology

end localCohomology
