/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# The category of polarized proper schemes

Objects of Polarized are pairs `(X ⟶ S, L)` with `X ⟶ S` proper, flat, and of finite
presentation, and `L` relatively ample on `X / S`. Morphisms are cartesian squares together
with an isomorphism of the pulled-back line bundle.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Polarized

/-- The terminal scheme `Spec ℤ` in universe `u`. -/
abbrev specZ : Scheme.{u} :=
  Spec (.of (ULift.{u} ℤ))

/-- Identity morphisms are sent to identity morphisms in `Sch / Spec ℤ`. -/
theorem schemeToOverSpecZ_map_id (T : Scheme.{u}) :
    (Over.homMk (𝟙 T) (specULiftZIsTerminal.hom_ext _ _) :
        Over.mk (specULiftZIsTerminal.from T) ⟶ Over.mk (specULiftZIsTerminal.from T)) =
      𝟙 (Over.mk (specULiftZIsTerminal.from T)) :=
  by
    ext
    change 𝟙 T = 𝟙 T
    rfl

/-- Composition of scheme morphisms is preserved in `Sch / Spec ℤ`. -/
theorem schemeToOverSpecZ_map_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Over.homMk (f ≫ g) (specULiftZIsTerminal.hom_ext _ _) :
        Over.mk (specULiftZIsTerminal.from X) ⟶ Over.mk (specULiftZIsTerminal.from Z)) =
      (Over.homMk f (specULiftZIsTerminal.hom_ext _ _) :
          Over.mk (specULiftZIsTerminal.from X) ⟶ Over.mk (specULiftZIsTerminal.from Y)) ≫
        (Over.homMk g (specULiftZIsTerminal.hom_ext _ _) :
          Over.mk (specULiftZIsTerminal.from Y) ⟶ Over.mk (specULiftZIsTerminal.from Z)) :=
  by
    ext
    rfl

/-- The functor sending a scheme to itself as an object of `Sch / Spec ℤ`. -/
def schemeToOverSpecZ : Scheme.{u} ⥤ Over specZ.{u} where
  obj T := Over.mk (specULiftZIsTerminal.from T)
  map f := Over.homMk f (specULiftZIsTerminal.hom_ext _ _)
  map_id := schemeToOverSpecZ_map_id
  map_comp := schemeToOverSpecZ_map_comp

end AlgebraicGeometry.Polarized
