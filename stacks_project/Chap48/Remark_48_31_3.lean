/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Restriction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.ModuleDerived
open AlgebraicGeometry.Scheme.Modules.IdealPowerComplex
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

universe v

/- Remark 48.31.3
For nested open immersions `i : U' ⟶ U` and `j : U ⟶ X` of Noetherian schemes, the
extension-by-zero object on `U'` admits a unique restriction morphism to the
extension-by-zero object on `U`, characterized by the compact-support restriction predicate. -/

