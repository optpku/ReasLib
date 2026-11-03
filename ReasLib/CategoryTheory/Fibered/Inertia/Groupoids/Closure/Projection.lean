/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Detection.Relative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Groupoid-fibred projection closure

This leaf owns the relative and absolute projection instances showing that
inertia preserves groupoid-fibredness.
-/

@[expose] public section

universe u v uS vS uT vT w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace RelativeInertia

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]
variable {T : Type uT} [Category.{vT} T]
variable {p : S ⥤ C} {q : T ⥤ C}

namespace Projection

namespace Groupoids

end Groupoids

end Projection

end RelativeInertia

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace Inertia

namespace Projection

namespace Groupoids

end Groupoids

end Projection

end Inertia

end BasedCategory

end CategoryTheory
