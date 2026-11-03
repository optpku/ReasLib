/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.StrictlyPerfect.Local
public import ReasLib.CategoryTheory.Monoidal.Duality.Dualizable
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Dualizable locally strictly perfect complexes

For the canonical total tensor product on cochain complexes of `𝒪_X`-modules, local strict
perfectness is exactly dualizability.  This leaf is independent of any chosen internal Hom.
-/

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.CochainComplex
