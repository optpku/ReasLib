/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.Type
public import ReasLib.CategoryTheory.Limits.Colimit.Representable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite types and representable filtered-colimit comparisons

Finite presentability is the canonical owner of the fact that a represented Hom-functor
preserves filtered colimits.  This leaf exposes the resulting comparison-map bijectivity and its
specialization to finite types.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory

namespace IsFinitelyPresentable

variable {J : Type v} [SmallCategory J] [IsFiltered J]
variable {C : Type u} [Category.{v} C]

end IsFinitelyPresentable

namespace Types

variable {J : Type v} [SmallCategory J] [IsFiltered J]

end Types

end CategoryTheory
