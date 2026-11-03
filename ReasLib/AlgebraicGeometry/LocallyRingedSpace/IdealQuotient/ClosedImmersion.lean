/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedSubspace.Basic
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealQuotient
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient.ClosedImmersion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed immersions defined by ideal quotients

This property leaf records that the explicit ideal quotient is the associated closed subspace.
The quotient sheaf, space, and inclusion remain owned by the lower `IdealQuotient` module.
-/

@[expose] public section

open AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.IdealQuotient

end AlgebraicGeometry.LocallyRingedSpace.IdealQuotient
