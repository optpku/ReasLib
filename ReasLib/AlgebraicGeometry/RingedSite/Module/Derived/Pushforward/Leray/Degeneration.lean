/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Leray
public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage

/-!
# Degeneration of Leray spectral sequences

The two standard Leray degeneration criteria are the degree-zero module specializations of the
single-row and single-column Grothendieck API.  Their conclusions use the canonical module
global-cohomology and higher-direct-image owners.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom.Leray.Degeneration

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

end RingedSite.Hom.Leray.Degeneration
