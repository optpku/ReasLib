/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.LowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.WeakSerre
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure

/-!
# Derived quasi-coherent modules on small algebraic-stack sites

The lisse-étale and flat-fppf derived quasi-coherent categories are the full
subcategories of the unbounded module derived categories with quasi-coherent
cohomology. Coefficients have universe `u`, while the sites have universe `u + 1`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace DerivedQCohLisseEtale

end DerivedQCohLisseEtale

namespace DerivedQCohFlatFppf

end DerivedQCohFlatFppf

end AlgebraicGeometry.AlgebraicStack
