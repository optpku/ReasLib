/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.MeromorphicSection

/-!
# Pointwise regularity of meromorphic sections

A meromorphic section of a module sheaf is regular at a point when its germ lies in the image of
the canonical map from the original module stalk to the meromorphic-section stalk.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.MeromorphicSection

open TopologicalSpace

variable {X : LocallyRingedSpace.{u}}
variable {L : SheafOfModules.RingedSite.ringedSiteModuleCategory
  (Opens.grothendieckTopology X.toTopCat) X.𝒪}

end AlgebraicGeometry.LocallyRingedSpace.MeromorphicSection
