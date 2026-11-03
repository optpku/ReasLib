/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FinitePresentation.Neighborhood
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site

/-!
# Finite Locally Free Module Sheaves on Ringed Spaces

The canonical properties are `SheafOfModules.IsFiniteLocallyFree` and
`SheafOfModules.IsFiniteLocallyFreeOfRank`.  This file supplies their point-neighborhood and
module-stalk views on a ringed space; it does not introduce competing property owners.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules

variable {X : RingedSpace.{u}}

namespace IsLocallyFree

end IsLocallyFree

namespace IsFiniteLocallyFree

end IsFiniteLocallyFree

namespace IsFiniteLocallyFreeOfRank

end IsFiniteLocallyFreeOfRank

end SheafOfModules
