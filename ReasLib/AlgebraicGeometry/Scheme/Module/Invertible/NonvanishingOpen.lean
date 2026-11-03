/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Power
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Nonvanishing opens of sections of invertible modules on schemes

This file relates nonvanishing opens of sections of invertible scheme modules to the
corresponding stalkwise constructions on the underlying ringed space.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

namespace Invertible

end Invertible

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.IsAffineOpen

end AlgebraicGeometry.IsAffineOpen

namespace AlgebraicGeometry.Scheme.Modules.Invertible

end AlgebraicGeometry.Scheme.Modules.Invertible
