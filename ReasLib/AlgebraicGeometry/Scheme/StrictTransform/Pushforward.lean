/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.AffineBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionsWithSupport.Pushforward

/-!
# Pushforward of strict transforms

This file records compatibility between strict transforms and pushforward along affine morphisms.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The morphism between strict-transform ambient schemes induced by base change of a morphism
over the same scheme. -/
abbrev strictTransformBaseChangeMap
    {S S' X Y : Scheme.{u}} (b : S' ⟶ S) (g : X ⟶ Y) (y : Y ⟶ S) :
    strictTransformAmbient b (g ≫ y) ⟶ strictTransformAmbient b y :=
  ((Over.pullback b).map
    (Over.homMk g : Over.mk (g ≫ y) ⟶ Over.mk y)).left

namespace Scheme.Modules

end Scheme.Modules

end AlgebraicGeometry
