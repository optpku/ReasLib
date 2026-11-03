/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafPseudofunctor

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.EtaleSheaf

#check (pullback : {X Y : Scheme.{u}} → (X ⟶ Y) →
  Sheaf Y.smallEtaleTopology (Type (u + 1)) ⥤
    Sheaf X.smallEtaleTopology (Type (u + 1)))

end AlgebraicGeometry.Scheme.EtaleSheaf
