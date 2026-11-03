/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

@[expose] public section

/-!
# Coherent cohomology under derived tensor

On a locally Noetherian scheme, the derived tensor product preserves bounded-above
complexes with coherent cohomology.
-/

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure
open scoped RingedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
