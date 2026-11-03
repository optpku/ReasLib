/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.Topology.Sheaf.HigherDirectImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying additive sheaves of higher direct images

For a morphism of ringed spaces, forgetting module structure commutes with higher direct image.
The primary interface is functorial; the objectwise theorem is its convenient projection for
ordinary module sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.HigherDirectImage.Underlying

variable {X Y : RingedSpace.{u}}
variable [HasInjectiveResolutions
  (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

end AlgebraicGeometry.RingedSpace.Hom.HigherDirectImage.Underlying
