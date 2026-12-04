/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.LocalEquality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Noetherian schemes and equality of maps to unramified schemes

This module re-exports Noetherian and locally Noetherian schemes together with
local equality criteria for maps over a base to an unramified scheme. In the
local equality material, agreement at a point and on its residue-field map
gives agreement on an open neighborhood.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Unramified

end AlgebraicGeometry.Unramified
