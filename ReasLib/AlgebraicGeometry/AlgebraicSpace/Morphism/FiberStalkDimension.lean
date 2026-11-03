/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.FiberStalkDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocalAt

/-!
# Fibre-stalk dimension of morphisms of algebraic spaces at a point

The dimension of the local ring of the fibre at a source point is tested on
étale scheme squares through that point, using the induced morphism of germs.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

open Scheme.Germ.MorphismProperty

namespace FiberStalkDimEqAt

end FiberStalkDimEqAt

end AlgebraicGeometry.AlgebraicSpace
