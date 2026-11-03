/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.CommonRefinement
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory
namespace Pro

universe u v

variable {C : Type u} [Category.{v} C]
variable (X Y : ℕᵒᵖ ⥤ C)
variable (r r₁ r₂ : SequentialHom X Y)
variable (reindex' : ℕ →o ℕ) (hle : r.reindex ≤ reindex')

/- Example 4.22.6 (1): every sequential pro-morphism has a monotone level representative. -/

/- Example 4.22.6 (2): monotone refinement does not change the represented pro-morphism. -/

/- Example 4.22.6 (3): equality is detected after a common monotone refinement. -/

end Pro
end CategoryTheory
