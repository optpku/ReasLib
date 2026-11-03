/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Composition
public import stacks_project.Chap59.Lemma_59_54_1

/-!
# Composition of compact-support étale direct images

The canonical comparison maps and sectionwise image for iterated direct image
with proper support.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme.Etale

#check (AlgebraicGeometry.Scheme.Etale.smallEtalePullbackCompIso :
  ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    smallEtalePullback g ⋙ smallEtalePullback f ≅ smallEtalePullback (f ≫ g))

#check (AlgebraicGeometry.Scheme.Etale.etaleAbelianPushforwardCompIso :
  ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    etaleAbelianPushforward f ⋙ etaleAbelianPushforward g ≅
      etaleAbelianPushforward (f ≫ g))

end AlgebraicGeometry.Scheme.Etale

end
