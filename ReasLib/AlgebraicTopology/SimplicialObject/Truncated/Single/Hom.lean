/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.Functor
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.Compatibility

/-!
@stack 0190

# Hom descriptions for concentrated truncated simplicial objects

This leaf reconstructs morphisms to and from `Truncated.concentrated B k` from compatible
top-degree data and packages the resulting natural equivalences and extensionality principles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open SimplexCategory
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

namespace concentrated

variable [HasZeroObject A]

end concentrated

end CategoryTheory.SimplicialObject.Truncated
