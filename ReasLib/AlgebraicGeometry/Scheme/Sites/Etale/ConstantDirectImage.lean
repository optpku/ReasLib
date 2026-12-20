/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback

/-!
# Direct image of a constant étale sheaf

For a morphism of schemes `f : Y ⟶ X` and a coefficient object `E`,
`CategoryTheory.Sheaf.pushforwardConstantSheaf` takes the direct image of the
constant sheaf with value `E` on the small étale site of `Y`. Its sections over
an étale `X`-scheme are the sections of that constant sheaf over the base change
to `Y`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u v v₁

namespace CategoryTheory.Sheaf

/-- Small-étale pushforward of a constant sheaf along a scheme morphism. -/
noncomputable abbrev pushforwardConstantSheaf {X Y : Scheme.{u}} (f : Y ⟶ X) {D : Type v}
    [Category.{v₁} D] [HasWeakSheafify X.smallEtaleTopology D]
    [HasWeakSheafify Y.smallEtaleTopology D] (E : D) :
    Sheaf X.smallEtaleTopology D :=
  ((Scheme.smallEtalePullback f).sheafPushforwardContinuous D X.smallEtaleTopology
      Y.smallEtaleTopology).obj
    ((constantSheaf Y.smallEtaleTopology D).obj E)

end CategoryTheory.Sheaf
