/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.CategoryTheory.Functor.RightKanExtension.Transitivity
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coskeletal simplicial objects

This leaf extends Mathlib's `SimplicialObject.IsCoskeletal` API with the universal mapping
equivalence from truncated objects, invariance under isomorphism, monotonicity in the truncation
level, and the corresponding unit-isomorphism criteria.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace IsCoskeletal

namespace truncation

/-- Maps into an `n`-coskeletal simplicial object are classified by maps between the
`n`-truncations. This uses only the right-Kan universal property carried by coskeletality; it does
not require a chosen coskeleton functor for all truncated objects. -/
@[stacks 018E "maps into a coskeletal object are classified by truncation"]
noncomputable def homEquiv (X : SimplicialObject C) (n : ℕ) [X.IsCoskeletal n]
    (V : SimplicialObject C) :
    (V ⟶ X) ≃ ((SimplicialObject.truncation n).obj V ⟶
      (SimplicialObject.truncation n).obj X) :=
  X.homEquivOfIsRightKanExtension
    (𝟙 ((SimplexCategory.Truncated.inclusion n).op ⋙ X)) V

end truncation

end IsCoskeletal

namespace coskAdj

namespace unit

end unit

end coskAdj

namespace Truncated

variable {n : ℕ}
variable [SimplicialObject.Truncated.HasPointwiseCoskeletons C n]

namespace cosk

end cosk

namespace coskeleton

end coskeleton

end Truncated

end CategoryTheory.SimplicialObject
