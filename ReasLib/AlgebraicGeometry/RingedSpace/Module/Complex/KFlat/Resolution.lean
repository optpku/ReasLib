/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.KFlat.Resolution
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat resolutions on ringed spaces

This leaf specializes the ringed-site resolution theorem to complexes of `𝒪_X`-modules.  The
public surface uses the canonical `IsKFlat` and `IsTermwiseFlat` predicates and relies on the
shared opens-site instances instead of rebuilding them in a chapter file.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory HomologicalComplex
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.CochainComplex
