/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Symmetric
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.NormalCone

/-!
# The normal cone as a subscheme of the normal bundle

The canonical morphism from the symmetric algebra of the conormal sheaf to the total
conormal algebra induces a morphism from the normal cone to the normal bundle.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X Z : Scheme.{u}}

end AlgebraicGeometry.Scheme
