/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Module.Limit.FinitePresentation

/-!
# Finite-type ideal sheaves over inverse limits of schemes

Finite-type ideal-sheaf data descends along directed inverse limits of quasi-compact,
quasi-separated schemes with affine transition maps.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.Limit.FiniteType

end AlgebraicGeometry.Scheme.IdealSheafData.Limit.FiniteType
