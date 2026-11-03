/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.KanExtension.Skeleton
public import ReasLib.AlgebraicTopology.SimplexCategory.EpiMono.Biproduct
public import ReasLib.CategoryTheory.Limits.Shapes.Biproducts.Diagonal

/-!
# Biproduct model for the skeleton of a concentrated truncated simplicial object

This leaf identifies each pointwise skeleton colimit with the biproduct indexed by epic simplex
morphisms and packages the identification naturally in the coefficient object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open SimplexCategory
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {A : Type u} [Category.{v} A]

namespace concentrated.skeleton.biproduct

variable [HasZeroObject A] [HasZeroMorphisms A]

namespace Internal

open skeleton.Internal

end Internal

end concentrated.skeleton.biproduct

end CategoryTheory.SimplicialObject.Truncated
