/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph

/-!
# Graph morphisms over a base scheme

The graph itself is the generic categorical `pullback.graph`.  This file owns
the geometric properties and reusable instances special to schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme.Hom

universe u

variable {X Y S : Scheme.{u}} (x : X ⟶ S) (y : Y ⟶ S) (g : X ⟶ Y)
  (hg : g ≫ y = x)

end Scheme.Hom
end AlgebraicGeometry
