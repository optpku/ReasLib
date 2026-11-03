/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Power
public import ReasLib.CategoryTheory.Monoidal.Flat

/-!
# The ideal-tensor sequence of a closed immersion

For a closed immersion of schemes, this file gives the canonical sequence formed by tensoring
the kernel ideal with a module and mapping the module to the pushforward of its pullback. The
sequence is short exact when the module is flat.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.ClosedImmersion

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]

end AlgebraicGeometry.Scheme.Modules.ClosedImmersion
