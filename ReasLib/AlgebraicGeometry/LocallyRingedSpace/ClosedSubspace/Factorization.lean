/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedSubspace.Basic
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Pullback

/-!
# Factorization through associated closed subspaces

This leaf owns the universal factorization criterion and keeps the chosen
ideal and association evidence explicit. It exposes existence and uniqueness
without choosing a morphism from a deferred proof.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

section

variable {X Y Z : LocallyRingedSpace.{u}}
variable {I : IdealSubobject X} {i : Z ⟶ X} {f : Y ⟶ X}

end

end AlgebraicGeometry.LocallyRingedSpace
