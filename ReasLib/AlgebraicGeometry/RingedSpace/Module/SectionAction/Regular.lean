/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.SectionAction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Regular local-section actions on module sheaves

This file characterizes monicity of a local-section action by regularity of its germs on the
canonical stalk modules.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace
