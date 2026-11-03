/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.Polarized

/-!
# Polarized algebraic-space families over a fixed algebraic space

The groupoid of pairs `(X ⟶ T, L)` with `X ⟶ T` a proper, flat, finitely presented morphism
of algebraic spaces and `L` relatively ample on `X / T`. Morphisms are cartesian squares over
`𝟙 T` together with an isomorphism of the pulled-back line bundle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry hiding QuasiSeparated QuasiCompact LocallyOfFinitePresentation Flat
open AlgebraicGeometry.AlgebraicSpace 

noncomputable section

universe u

namespace AlgebraicGeometry.Polarized

end AlgebraicGeometry.Polarized
