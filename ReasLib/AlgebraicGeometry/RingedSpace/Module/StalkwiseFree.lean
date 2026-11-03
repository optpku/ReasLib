/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition

/-!
# Stalkwise free module sheaves

This leaf owns the pointwise freeness condition for module sheaves on a ringed space.  It is
independent of local-ring hypotheses, finite-generation conditions, and quasi-coherence.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Modules
