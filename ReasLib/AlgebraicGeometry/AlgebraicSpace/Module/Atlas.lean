/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallSheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Equivalence

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

set_option backward.privateInPublic true
set_option maxHeartbeats 800000

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.Atlas

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

set_option backward.isDefEq.respectTransparency false

end AlgebraicGeometry.AlgebraicSpace.Modules.Atlas
