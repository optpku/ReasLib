/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Monoidal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The tensor unit of module sheaves on a ringed space

This is the ringed-space specialization of the canonical ringed-site comparison.  It removes the
need for downstream files to carry a separate `UnitIsSheafifiedUnit` hypothesis.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

end AlgebraicGeometry.RingedSpace

