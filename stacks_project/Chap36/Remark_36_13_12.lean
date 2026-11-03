/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Extension.Support.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.Hom.IsFlat

noncomputable section

universe u

/- Remark 36.13.12: the supported retract extension can be chosen so that the map
from `P` to its restriction induces an isomorphism on cohomology sheaves in every
degree strictly above any prescribed cutoff. -/

