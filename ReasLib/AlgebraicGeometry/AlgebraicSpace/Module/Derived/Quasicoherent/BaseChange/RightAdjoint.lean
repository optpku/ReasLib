/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.BaseChange
public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.CategoryTheory.Adjunction.BaseChange

/-! # Right-adjoint derived base change

The canonical derived base-change transformation induces a right-adjoint mate,
which is invertible for Tor-independent cartesian squares.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.BaseChange

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}

section Square

variable (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
variable [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
variable [QuasiCompact g] [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g']
variable (sq : IsPullback g' f' f g)

end Square

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.BaseChange
