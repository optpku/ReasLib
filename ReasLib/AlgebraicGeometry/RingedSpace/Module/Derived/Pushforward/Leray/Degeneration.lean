/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Leray.Degeneration
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Underlying.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degeneration of the ringed-space Leray spectral sequence

These are the opens-ringed-site specializations of the single-row and single-column
Grothendieck degeneration criteria.  Their surface uses the canonical underlying-sheaf global
cohomology and higher-direct-image owners.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry RingedSpace.Hom
open RingedSpace.Module.Derived.Sections.Underlying

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleLeray.Degeneration

variable {X Y : RingedSpace.{u}}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
variable [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u})]

end AlgebraicGeometry.RingedSpace.ModuleLeray.Degeneration
