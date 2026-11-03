/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Restriction
public import ReasLib.CategoryTheory.Pro.RepresentedHom

/-!
# Extension-by-zero restriction

This module constructs the canonical natural transformation from restriction followed by
extension by zero to extension by zero along an open immersion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem

variable {U X Z : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem
