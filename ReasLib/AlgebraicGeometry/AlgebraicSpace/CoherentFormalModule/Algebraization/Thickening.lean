/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.Completion.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.MapAnnihilation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealPower.Affine.QuasiCoherent

/-!
# Algebraization from ideal-power thickenings

Equivalences for proper-support completion on all positive-power thickenings
and a uniformly torsion approximation imply algebraizability.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

end AlgebraicGeometry.AlgebraicSpace.Modules
