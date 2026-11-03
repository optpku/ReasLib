/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Vanishing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech acyclicity of pushforwards of injective module sheaves

This leaf owns the source-independent direct-image consequence of injectivity.  The reusable
object property is `ModuleCech.IsAcyclic`; degreewise vanishing is exposed as an ordinary theorem
rather than as an instance.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace ModuleCech

variable {X Y : RingedSpace.{u}}

end ModuleCech

end AlgebraicGeometry.RingedSpace

end
