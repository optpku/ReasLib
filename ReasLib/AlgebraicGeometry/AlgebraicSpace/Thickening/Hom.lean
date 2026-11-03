/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening

/-!
# Morphisms of thickenings of algebraic spaces

Compatible maps of base-algebra structure sheaves determine unique morphisms
of thickenings over the base algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Thickening

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Thickening
