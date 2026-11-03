/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat.Criteria
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat

/-!
# Point-local finite-free factorizations

This leaf specializes the generic ringed-site flatness criterion to a single point of a ringed
space. The categorical factorization is the primary API; the finite-matrix statement is a
source-facing view for calculations with sections.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules.FlatAt

variable {X : RingedSpace.{u}} (F : X.Modules)

end AlgebraicGeometry.RingedSpace.Modules.FlatAt
