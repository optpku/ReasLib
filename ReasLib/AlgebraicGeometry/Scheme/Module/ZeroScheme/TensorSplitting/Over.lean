/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.TensorSplitting
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Tensor-section splittings over a base scheme

This file equips the schemes in a tensor-section splitting with their natural
maps to a common base and records the geometric properties of those maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TensorSectionSplitting

variable {S : Scheme.{u}} (Y : Over S)
variable {L₁ L₂ : Y.left.Modules}

end AlgebraicGeometry.Scheme.TensorSectionSplitting
