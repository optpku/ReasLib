/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

#check (HasProperSupport f :
  (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) → (V : Y.Etale) →
    F.obj.obj (op ((smallEtalePullback f).obj V)) → Prop)

variable [LocallyOfFiniteType f]

variable [IsSeparated f]

end AlgebraicGeometry.Scheme.Etale
