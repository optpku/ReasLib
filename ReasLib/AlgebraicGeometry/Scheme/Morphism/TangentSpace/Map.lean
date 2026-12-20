/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Basic

/-!
# Maps on relative tangent spaces

This file defines the maps on relative cotangent and tangent spaces induced by
a morphism of schemes over a common base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism of schemes over a common base induces a map on relative Kähler
differentials at each point. -/
noncomputable def relativeCotangentMapAt
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    -- Local instance justification (defeq pin): restrict the source cotangent module along
    -- the stalk map through which the induced differential map is linear.
    let _ : Module (Y.presheaf.stalk (f x))
        (CommRingCat.KaehlerDifferential ((f ≫ g).stalkMap x)) :=
      Module.compHom _ (f.stalkMap x).hom
    CommRingCat.KaehlerDifferential (g.stalkMap (f x)) →ₗ[Y.presheaf.stalk (f x)]
      CommRingCat.KaehlerDifferential ((f ≫ g).stalkMap x) :=
  ModuleCat.Hom.hom <|
    @CommRingCat.KaehlerDifferential.map
      (S.presheaf.stalk ((f ≫ g) x))
      (Y.presheaf.stalk (f x))
      (S.presheaf.stalk ((f ≫ g) x))
      (X.presheaf.stalk x)
      (g.stalkMap (f x))
      ((f ≫ g).stalkMap x)
      (𝟙 _)
      (f.stalkMap x)
      (by rw [Category.id_comp, stalkMap_comp]; rfl)

end AlgebraicGeometry.Scheme.Hom
