/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Derived.QuasiCoherent

/-!
# Quasi-coherent derived objects with small cohomology

The enlarged chaotic affine presentation has effective module universe `u` when
all sections of its cohomology modules are `u`-small.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} (X : GroupoidsOver S)

namespace SmallQC

end SmallQC

end AlgebraicGeometry.GroupoidsOver
