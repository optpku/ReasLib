/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeletal
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Between.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Chosen skeleta and skeletal simplicial objects

This file connects the intrinsic predicate `SimplicialObject.IsSkeletal` to a chosen objectwise
skeleton.  The primary comparison requires a skeleton only for the single truncated object under
consideration; APIs involving `skAdj` are compatibility bridges for ambient categories carrying
all skeleta.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace Truncated.skeleton

/-- The canonical comparison from a chosen skeleton of the truncation of `X` to `X`. -/
noncomputable def counit (X : SimplicialObject C) (n : ℕ)
    [((SimplicialObject.truncation n).obj X).HasSkeleton] :
    ((SimplicialObject.truncation n).obj X).skeleton ⟶ X :=
  desc ((SimplicialObject.truncation n).obj X) X (𝟙 _)

namespace counit

end counit

end Truncated.skeleton

namespace IsSkeletal

namespace counit

end counit

end IsSkeletal

namespace Truncated.skeleton

end Truncated.skeleton

namespace Truncated.sk

variable {n : ℕ}

end Truncated.sk

namespace skAdj.counit

end skAdj.counit

end CategoryTheory.SimplicialObject
