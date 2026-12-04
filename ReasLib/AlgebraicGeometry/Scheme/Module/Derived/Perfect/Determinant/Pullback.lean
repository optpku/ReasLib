/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Sections

/-!
# Determinants and pullback of sections

This module re-exports the perfect-complex determinant interface for schemes
and the pullback of global sections on ringed spaces. The latter is induced
by the unit of the module pullback–pushforward adjunction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PerfectDerived.TorNegOneZero

variable {X Y : Scheme.{u}}

namespace Determinant

namespace Pullback

end Pullback
end Determinant

end AlgebraicGeometry.Scheme.PerfectDerived.TorNegOneZero
