/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigEtale

/-!
# Locally Noetherian rig-étale morphisms of formal algebraic spaces

The full subcategory of morphisms of functors of points whose source and target
are locally Noetherian formal algebraic spaces and whose structure morphism is
rig-étale.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty AlgebraicGeometry
open AlgebraicGeometry.FormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace LocallyNoetherianRigEtaleOver

end LocallyNoetherianRigEtaleOver

end AlgebraicGeometry.FormalAlgebraicSpace
