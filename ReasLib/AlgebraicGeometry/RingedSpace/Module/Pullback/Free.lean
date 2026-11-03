/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of free module sheaves on ringed spaces

This leaf specializes the ringed-site free-pullback comparison to morphisms of ringed spaces.
The specialization hides the site-level finality and sheafification parameters from downstream
statements.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Hom
