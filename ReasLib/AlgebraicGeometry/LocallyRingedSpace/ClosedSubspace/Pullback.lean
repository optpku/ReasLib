/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedSubspace.Factorization
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Pullback.LocalGeneration

/-!
# Pullbacks of associated closed subspaces

The inverse-image ideal is owned by `LocallyRingedSpace.IdealSubobject.pullback`.
This file records its universal closed-subspace property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

section

variable {X Y Z Z' : LocallyRingedSpace.{u}}
variable {f : X ⟶ Y} {I : IdealSubobject Y} {i : Z ⟶ Y} {i' : Z' ⟶ X}

end

end AlgebraicGeometry.LocallyRingedSpace
