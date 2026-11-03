/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Torsion
public import ReasLib.Algebra.Module.IdealPower.Torsion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.RegularPrincipal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.SectionAction.Regular
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.InternalHom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Torsion and regularity for locally principal ideal sheaves

This file is the ringed-space specialization of ideal-power torsion.  It identifies the generic
tensor-power kernel with the usual stalkwise ideal-power annihilator, then relates torsion
freeness to multiplication by local generators of a locally principal regular ideal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SheafOfModules.RingedSite.IdealSheaf
open scoped ModuleRestriction

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf

variable {X : RingedSpace.{u}}

namespace Chart

end Chart

namespace PowerTorsion

end PowerTorsion

namespace IsRegularPrincipal

end IsRegularPrincipal

end AlgebraicGeometry.RingedSpace.IdealSheaf
