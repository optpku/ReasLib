/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.VirtualRank
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Newton
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TensorProduct

/-!
# Tensor product imports for derived Chern classes

This module re-exports the derived Chern class and Newton polynomial interfaces
alongside the derived tensor product of modules on a ringed space. The tensor
product imports include the closure of perfect complexes under derived tensor
products.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Derived

open RingedSpace.ModuleDerived

namespace IsDefined

end IsDefined

namespace IsDefined

end IsDefined

end AlgebraicGeometry.ChernClass.Derived
