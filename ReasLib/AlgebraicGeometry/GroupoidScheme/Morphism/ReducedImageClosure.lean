/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Morphism
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Composition.Open
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Subset

/-!
# Composition on reduced image closures of groupoid-scheme morphisms

This module records the restriction of target composition to the reduced closure of an
arrow-map image and its set-theoretic stability over a field-spectrum object scheme.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.GroupoidScheme.Hom

/-- The target-groupoid composition restricted to the fibre product of the reduced closure of
the arrow-map image with itself. -/
noncomputable def reducedImageClosureComposition {S : Scheme.{u}}
    {G₁ G₂ : GroupoidScheme S} (f : Hom G₁ G₂) :
    Limits.pullback
      (Scheme.Hom.reducedImageClosureιOver f.arrow ≫ G₂.s)
      (Scheme.Hom.reducedImageClosureιOver f.arrow ≫ G₂.t) ⟶ G₂.R :=
  let i := Scheme.Hom.reducedImageClosureιOver f.arrow
  pullback.map (i ≫ G₂.s) (i ≫ G₂.t) G₂.s G₂.t i i (𝟙 G₂.U)
    (Category.comp_id _) (Category.comp_id _) ≫ G₂.c

end AlgebraicGeometry.GroupoidScheme.Hom
