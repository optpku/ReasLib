/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Limit.Truncation
public import ReasLib.AlgebraicGeometry.RingedSite.Module.WeaklyContractible
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Products
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Single
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived completeness from weakly contractible objects

Weakly contractible objects provide the local negative-degree vanishing needed by the lower-
truncation comparison criterion.  This leaf keeps that specialization separate from the generic
basiswise criterion.
-/

open CategoryTheory CategoryTheory.Limits Opposite
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

noncomputable section

universe t z u v w

namespace RingedSite.Hom.ModuleDerived.Limit

variable [UnivLE.{max u v, z}]

namespace Basis

end Basis

namespace Comparison

end Comparison

namespace Product

end Product

namespace Single

end Single

end RingedSite.Hom.ModuleDerived.Limit

end
