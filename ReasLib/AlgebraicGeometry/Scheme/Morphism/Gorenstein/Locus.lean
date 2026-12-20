/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Gorenstein

/-!
# Gorenstein loci of scheme morphisms
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The subset of the source where a scheme morphism is Gorenstein at the point. -/
def gorensteinLocus (f : X ⟶ Y) : Set X :=
  {x | f.gorensteinAt x}

end AlgebraicGeometry.Scheme.Hom
