/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Annihilator
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quotient modules from annihilator containment

The generic quotient-module construction is phrased using sectionwise annihilation on a ringed
site.  For modules on a ringed space, the source-facing hypothesis is instead the subobject
containment `I ≤ Ann(F)`.  This file is the bridge between those two interfaces.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.IdealSheaf
open SheafOfModules.RingedSite.IdealSheaf.Quotient
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf

variable {X : RingedSpace.{u}}

namespace Quotient

end Quotient

end AlgebraicGeometry.RingedSpace.IdealSheaf
