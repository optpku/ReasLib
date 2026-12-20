/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Base change of groupoids in algebraic spaces

Base change along a morphism of algebraic spaces transports groupoid structure through
preservation of pullbacks. The slice-adjunction counit gives the projection morphism over
the original base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The base-changed composition map, transported through the composable-arrow comparison. -/
def baseChangeComposition {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    pullback ((Over.pullback f).map G.s) ((Over.pullback f).map G.t) ⟶
      (Over.pullback f).obj G.R :=
  (PreservesPullback.iso (Over.pullback f) G.s G.t).inv ≫ (Over.pullback f).map G.c

end AlgebraicGeometry.GroupoidAlgebraicSpace
