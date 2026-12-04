/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.Category
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Compactifications and calculus of fractions

This module re-exports the category of compactifications over a base scheme, whose
objects are quasi-compact open immersions into schemes proper over the base. It
also exports Mathlib's quasi-separated morphisms and the calculus of fractions
for categorical localization.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Compactification

end AlgebraicGeometry.Scheme.Compactification
