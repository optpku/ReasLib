/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberRank

/-!
# Maps on fibers of scheme modules

A morphism of scheme modules induces a linear map between the residue-field fibers at every
point.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
