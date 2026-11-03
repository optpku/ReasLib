/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Stalks of cohomology of derived modules

This leaf owns the stalk of a cohomology sheaf as a bundled module over the local stalk ring. It
also provides the pointwise finite-free predicate used by geometric loci.
-/

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

namespace Cohomology

end Cohomology

end AlgebraicGeometry.RingedSpace.ModuleDerived
