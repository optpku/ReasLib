/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FiniteFreeRetract.Lifting
import StacksCheckRecall

@[expose] public section

/- Lemma 20.46.5: a morphism from a finite-free retract `𝒪_X`-module locally lifts through an
epimorphism.  The ReasLib owner separates the restriction-level predicate, the point-neighborhood
view, and the open-cover view; it also exposes the more general locally finite-free-retract
source theorem. -/

#check @AlgebraicGeometry.RingedSpace.Modules.IsLiftableOn
#check @AlgebraicGeometry.RingedSpace.Modules.IsLocallyLiftableAt
