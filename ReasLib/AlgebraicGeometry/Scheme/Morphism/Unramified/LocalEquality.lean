/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Diagonal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equality for Morphisms to an Unramified Scheme

Two morphisms over a common base to a scheme unramified over that base agree on an open
neighborhood when they have the same value and induce the same residue-field map at a point.
If the target morphism is also separated and the source scheme is connected, this agreement
forces the morphisms to be equal globally.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

variable {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
variable {f g : X ⟶ Y} {x : X} {y : Y}

end AlgebraicGeometry

namespace AlgebraicGeometry.Unramified

end AlgebraicGeometry.Unramified
