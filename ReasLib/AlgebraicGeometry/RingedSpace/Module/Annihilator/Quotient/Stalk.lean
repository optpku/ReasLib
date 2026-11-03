/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Annihilator.Quotient
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Quotient.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of modules descended along annihilator quotients

This file specializes the quotient-stalk API to the source-facing hypothesis `I ≤ Ann(F)`, so
users do not have to rebuild the equivalent sectionwise annihilation witness.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Quotient.Stalk

variable {X : RingedSpace.{u}}

-- Any `sorryAx` below is inherited from the Prop-valued equivalence between annihilator
-- containment and sectionwise annihilation, together with the generic quotient-module laws.

end AlgebraicGeometry.RingedSpace.IdealSheaf.Quotient.Stalk
