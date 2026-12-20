/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Sheafification
public import Mathlib.CategoryTheory.Whiskering

/-!
# Concrete maps out of Type-u big étale sheafification

The big étale sheafification evaluates a small-site sheafification at the
identity chart of each test scheme. Applying the actual local sheafification
lift at that chart constructs its map into a given big étale sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.EtaleSheafification

variable {S : Scheme.{u}}

/-- The identity-on-schemes arrow from a test scheme to its identity étale chart over S. -/
def toIdentityChart (T : Over S) :
    T ⟶ ((Scheme.Etale.forget T.left) ⋙ Over.map T.hom).obj
      (Scheme.Etale.mk (𝟙 T.left)) :=
  Over.homMk (𝟙 T.left) (by
    change 𝟙 T.left ≫ (𝟙 T.left ≫ T.hom) = T.hom
    simp)

end AlgebraicGeometry.Scheme.EtaleSheafification
