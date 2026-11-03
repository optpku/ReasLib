/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Cohomology.RHomExt
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition

/-! The specified comparison between scalar-restricted sections and the
proper-pushforward presentation of cohomology over a field. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.DerivedQCoh.ProperDualizingComplex

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.Cohomology

variable {k : Type u} [Field k] {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived.Cohomology
