/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Ext
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basis-local criteria for derived pushforward cohomology

Negative cohomology vanishing is recorded first as a reusable predicate on the canonical preimage
cohomology presheaf.  The internal-Hom specialization is a separate bridge, so the cohomological
local-to-global API does not require a closed monoidal structure.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.MonoidalClosed
open scoped CartesianClosed DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.CohomologyBasis

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.CohomologyBasis

end
