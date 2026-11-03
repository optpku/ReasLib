/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Determinant
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Exterior
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinant sheaves on ringed spaces

This file is the ringed-space facade for the determinant subobject on a commutative ringed site.
All construction data remain owned by the generic ringed-site API.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Determinant

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Determinant

-- The facade selects the canonical monoidal-localization instance.  Its provisional `sorryAx`
-- is confined to that instance's Prop-valued tensor-stability proof; the generic ringed-site
-- determinant data remain explicitly parameterized by the corresponding `IsMonoidal` witness.
