/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Local
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.IdealPowerTorsion

@[expose] public section

open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

#check localRingMap

#check stalkIdeal

#check openStalkRingEquiv
#check ambientLocalRingMap

#check completedLocalRing

#check completedIdeal

#check completedMaximalIdeal

#check enatToEInt

#check closedFiberOpenPoint

#check algebraizationClosedSubset

end AlgebraicGeometry.Scheme.CoherentFormalModules
