/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology over a localized ringed site

The localization `X/U` has terminal object `Over.mk (𝟙 U)`.  This file owns the derived
cohomology comparison at that object; chapter files only recall the statement.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleDerived.Localization

variable  (U : X)
variable [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleDerived.Localization
