/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveAdjunction
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The additive structure on geometric inverse image

The geometric inverse image transports the actual zero, negation and addition
maps of an additive sheaf through its canonical finite-product comparisons.
The resulting adjunction compares with the small-chart additive construction.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleAdditive.ForgetComparison
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Forget only the additive structure, retaining the original section types. -/
abbrev forgetAdd (X : AlgebraicSpace S) :=
  sheafCompose (smallEtaleTopology X) (forget AddCommGrpCat.{u})

end AlgebraicGeometry.AlgebraicSpace.EtaleAdditive.ForgetComparison
