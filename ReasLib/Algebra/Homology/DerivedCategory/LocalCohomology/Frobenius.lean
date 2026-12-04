/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.BaseChange

/-!
# Frobenius and local-cohomology base change

This module re-exports the fact that vanishing of a prime in a ring is
preserved by ring maps, the characteristic condition used for Frobenius.
Its local-cohomology imports bring together Čech constructions, derived
extension of scalars for ideal-power torsion, and adjunctions for base change.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.CechCompletion

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

end CategoryTheory.DerivedCategory.LocalCohomology
