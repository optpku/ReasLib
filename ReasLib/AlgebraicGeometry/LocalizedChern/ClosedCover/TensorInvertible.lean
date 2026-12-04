/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Nonnegative.Basic
public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.TensorInvertible

/-!
# Localized Chern classes and tensoring with invertible sheaves

This module re-exports the imports for studying how derived Chern classes behave
when a complex is tensored with an invertible sheaf. It also gathers localized
extensions on closed covers and the nonnegative-degree setting for sums and
composition of bivariant classes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators DirectSum CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open RingedSpace ModuleDerived

end AlgebraicGeometry.LocalizedChern
