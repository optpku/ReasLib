/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Continuous
import StacksCheckRecall

@[expose] public section

/- The site-presented structure map and its module direct/inverse images are canonical ReasLib
owners.  This auxiliary chapter file is only a compatibility recall surface. -/
#check @SheafOfModules.RingedSite.moduleStructureMap
#check @SheafOfModules.RingedSite.modulePushforward
#check @SheafOfModules.RingedSite.modulePullback

/- Same-site change of structure sheaf is represented by a bundled ringed-site morphism; its
module pullback, adjunction, and extension-of-scalars view are shared ReasLib data. -/

