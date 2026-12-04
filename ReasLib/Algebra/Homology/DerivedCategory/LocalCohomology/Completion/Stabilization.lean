/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.WithBotTop
public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.RingTheory.Spectrum.Prime.AssociatedSubset
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.ClosedSupport
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Completion
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.DerivedCompletion.Annihilator

/-!
# Adic local cohomology and closed support

This module re-exports the tower of local cohomology of adic quotients
and tools for derived completion and annihilators. It also exposes
cohomology with closed support, the dimension of specialization chains,
and the locus of primes whose closures meet `V(I)` only inside `V(J)`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology
