/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallySmooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Formal smoothness and lifting against thickenings

This module re-exports formal smoothness defined on affine coordinate rings, the
theory of scheme thickenings, and categorical lifting properties. The thickening
API includes finite-order thickenings defined by nilpotent ideals and first-order
thickenings defined by square-zero ideals.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.FormallySmooth

variable {X S : Scheme.{u}} (f : X ⟶ S)

end AlgebraicGeometry.FormallySmooth
