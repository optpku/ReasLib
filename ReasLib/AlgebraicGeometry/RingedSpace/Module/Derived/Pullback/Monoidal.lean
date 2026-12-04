/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal

/-!
# Monoidal derived pullback for ringed spaces

This module re-exports derived pullback and derived tensor products of modules on ringed spaces,
together with the monoidal structure on ordinary pullback of module sheaves. It also re-exports
the ringed-site construction of strong monoidal derived pullback using K-flat complexes with flat
terms and an invertible comparison with ordinary pullback.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u

namespace AlgebraicGeometry.RingedSpace.modulePullbackDerived
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

end AlgebraicGeometry.RingedSpace.modulePullbackDerived
