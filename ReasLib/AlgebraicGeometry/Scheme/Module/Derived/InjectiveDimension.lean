/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Injective dimension and cohomology base change

This module re-exports injective amplitude in derived categories, measured by
the degrees supporting a representative complex of injectives. It also gathers
the scheme cohomology base-change comparisons, including their affine charts
and stalk maps, and the theory of noetherian schemes.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
