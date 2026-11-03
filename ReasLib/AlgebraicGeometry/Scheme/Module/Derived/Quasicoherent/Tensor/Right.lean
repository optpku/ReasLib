/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-!
# Fixed-right derived tensor with quasicoherent cohomology

This module restricts fixed-right derived tensor to derived module sheaves whose cohomology is
quasicoherent.
-/

@[expose] public section

open CategoryTheory DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

namespace tensorRight

end tensorRight

end AlgebraicGeometry.Scheme.DerivedQCoh
