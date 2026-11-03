/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude.Triangulated
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude.Retracts
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Triangles and summands of Tor-amplitude objects

This is the ringed-space view of the generic `DerivedTensor.TorAmplitude` closure API.  The
source-facing statements use the intrinsic `D(𝒪_X)` object property and do not expose stalk
transport or the complex-level tensor instances used by the generic owner.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.TorAmplitude

variable {X : RingedSpace.{u}} {a b : ℤ}

end AlgebraicGeometry.RingedSpace.ModuleDerived.TorAmplitude
