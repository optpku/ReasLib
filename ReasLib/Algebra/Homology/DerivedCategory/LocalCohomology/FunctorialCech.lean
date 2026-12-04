/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.OrderedCech
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family

/-!
# Ordered Čech complexes and change of rings

This module re-exports ordered Čech complexes built from module localizations
and explicit finite generating families for ideals. It also provides the
adjunction between derived extension and restriction of scalars along a
homomorphism of commutative rings.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ComplexShape

universe u v

namespace CategoryTheory.DerivedCategory.LocalCohomology

end CategoryTheory.DerivedCategory.LocalCohomology
