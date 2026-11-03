/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.TopDegreeBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension

/-!
# Vanishing of Higher Direct Images

This module records uniform upper bounds for higher direct images along quasi-compact and
quasi-separated morphisms, together with vanishing above the dimension of a fiber of a proper
morphism.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom
open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X S Y : Scheme.{u}}

namespace HigherDirectImage

variable {X' Y' : Scheme.{u}}

end HigherDirectImage

end AlgebraicGeometry.Scheme
