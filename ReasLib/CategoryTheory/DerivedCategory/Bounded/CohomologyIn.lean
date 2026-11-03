/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.Homology
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology.Bounded
public import ReasLib.CategoryTheory.Pretriangulated.Homological.ShiftVanishing
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded Derived Objects with Cohomology in an Object Property

This file provides the degree-zero embedding and the homological structure on the lifted
cohomology functor for `DerivedCategory.Bounded.CohomologyIn P`.  The functor and its computation
API are owned by `CohomologyIn.Homology.Bounded`; this bridge adds the bounded-support structure
needed by the `K₀` layer.
-/

open CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.Bounded.CohomologyIn

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
variable (P : ObjectProperty A)

namespace Single

namespace functor

end functor

end Single

namespace Homology

end Homology

end CategoryTheory.DerivedCategory.Bounded.CohomologyIn
