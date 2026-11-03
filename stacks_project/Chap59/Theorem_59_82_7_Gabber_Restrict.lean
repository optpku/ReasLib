/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Effacement

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

#check
  (AlgebraicGeometry.Scheme.Etale.smallEtalePullback_obj_terminal :
    ∀ {X Z : Scheme.{u}} (i : Z ⟶ X) [HasTerminal X.Etale] [HasTerminal Z.Etale],
      (smallEtalePullback i).obj (terminal X.Etale) ≅ terminal Z.Etale)

end AlgebraicGeometry.Scheme.Etale
