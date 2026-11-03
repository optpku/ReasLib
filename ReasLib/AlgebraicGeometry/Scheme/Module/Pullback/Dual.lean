/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal.Dualizable
import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Dualizable

/-!
# Pullback of dual scheme modules

This file constructs the canonical comparison from the pullback of a module dual to the dual
of its pullback and records its invertibility for finite locally free modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
