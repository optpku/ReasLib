/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.AffineBase
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.FlatBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Vanishing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative.Characterization

/-!
# Serre Vanishing for Higher Direct Images

This module records eventual vanishing of positive higher direct images of coherent modules
twisted by relatively ample invertible modules along proper morphisms over Noetherian schemes.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.HigherDirectImage

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.HigherDirectImage
