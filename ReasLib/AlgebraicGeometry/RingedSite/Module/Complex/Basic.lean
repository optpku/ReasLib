/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic

@[expose] public section

/-!
# Homology structures for complexes of modules on ringed sites

The abelian category of module sheaves carries canonical homology data. This file owns that data
below the derived-category layer so complex-level APIs can use it without a reverse dependency on
derived categories.
-/

open CategoryTheory
open SheafOfModules.RingedSite (ringedSiteModuleCategory)

noncomputable section

namespace RingedSite.ModuleCat

end RingedSite.ModuleCat

universe u v w z

namespace RingedSite.CommRingPresentation

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable (O : Sheaf J CommRingCat.{w}) [UnivLE.{max u v, z}]

end RingedSite.CommRingPresentation
