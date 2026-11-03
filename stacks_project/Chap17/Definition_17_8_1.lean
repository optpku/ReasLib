/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration.Neighborhood
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry TopologicalSpace

universe u

/- The arbitrary-site owner for local generation by sections is the canonical property
`SheafOfModules.IsLocallyGeneratedBySections`. -/
#check fun {X : RingedSpace.{u}} (F : X.Modules) ↦
  (SheafOfModules.IsLocallyGeneratedBySections F : Prop)

/- Definition 17.8.1 (01B2): on an opens site, the canonical cover-based property is equivalent
to the source's pointwise open-neighborhood formulation. -/

