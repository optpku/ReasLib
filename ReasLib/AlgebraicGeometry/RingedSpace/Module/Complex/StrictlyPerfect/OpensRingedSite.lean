/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.StrictlyPerfect.Local
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.StrictlyPerfect.Local
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Locally strictly perfect complexes on the opens ringed site

This leaf compares the source-facing single-open-cover property on a ringed space with the
cover-wise localization property on its canonical opens ringed site.
-/

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.CochainComplex
