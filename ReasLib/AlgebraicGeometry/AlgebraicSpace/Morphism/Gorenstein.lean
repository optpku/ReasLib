/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Gorenstein
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat

/-!
# Gorenstein morphisms of algebraic spaces at a point

A morphism of algebraic spaces is Gorenstein at a point when some étale
scheme square over it has top arrow Gorenstein at a germ mapping to that
point.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace GorensteinAt

end GorensteinAt

end AlgebraicGeometry.AlgebraicSpace
