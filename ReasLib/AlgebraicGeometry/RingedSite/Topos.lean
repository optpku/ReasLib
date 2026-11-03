/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying topoi of ringed-site morphisms

This module exposes the site-presented morphism of topoi underlying a morphism of ringed sites.
The separate `Topos/TwoMorphism` leaf contains the corresponding structure-sheaf `2`-cell API.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe uX vX uY vY w t

namespace RingedSite.Hom

section PresentedTopos

variable [UnivLE.{max uX vX, t}] [UnivLE.{max uY vX, t}]

end PresentedTopos

section PresentedTopos

variable [UnivLE.{max uX vX, t}] [UnivLE.{max uY vX, t}]

end PresentedTopos

end RingedSite.Hom
