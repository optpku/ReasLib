/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.RegularPrincipal
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry.RingedSpace

/- Lemma 20.55.9 (0F9W): for an action-monic complex `K` and an invertible module `L`,
`η[I] (K ⊗ L)` is canonically isomorphic to `η[I] K ⊗ L`. -/

#check @CategoryTheory.MonoidalCategory.isFlat_of_isInvertibleObject

