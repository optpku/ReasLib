/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AtlasDescent

/-! # Descent of quasi-coherent morphisms along a scheme atlas -/

@[expose] public section

open CategoryTheory

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.QCoh

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}

end AlgebraicGeometry.AlgebraicSpace.QCoh
