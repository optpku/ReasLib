/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Picard
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback on Picard groups of ringed spaces

Pullback of module sheaves is strong monoidal, so the generic Picard-group functor sends it to
an additive homomorphism.  This file exposes that construction in ringed-space language and
records its action on representatives, identities, and composites.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X Y Z : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Hom
