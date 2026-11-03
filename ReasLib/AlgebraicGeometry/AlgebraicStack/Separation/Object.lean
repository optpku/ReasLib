/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiSeparated
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ChangeOfBase
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Separation axioms for algebraic stacks

An algebraic stack over `S` is DM, quasi-DM, separated, or quasi-separated over
`S` when its structure morphism is. Absolute versions are the same properties
after viewing the stack over `Spec ℤ` by postcomposing the projection along the canonical map to `Spec ℤ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsDMOver

end IsDMOver

namespace IsQuasiDMOver

end IsQuasiDMOver

namespace IsSeparatedOver

end IsSeparatedOver

namespace IsQuasiSeparatedOver

end IsQuasiSeparatedOver

namespace IsDM

end IsDM

namespace IsQuasiDM

end IsQuasiDM

namespace IsSeparated

end IsSeparated

end AlgebraicGeometry.AlgebraicStack
