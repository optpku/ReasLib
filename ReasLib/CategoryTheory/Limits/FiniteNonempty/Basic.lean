/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Discrete.Basic
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite nonempty limits and colimits

This leaf owns the universe-stable existence classes and their basic shape projections.
Explicit product constructions live in `FiniteNonempty.Products`; construction criteria are
separated into `FiniteNonempty.Criteria`.
-/

@[expose] public section

universe w v' u' v u

namespace CategoryTheory.Limits

open CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- A category has finite nonempty limits if it has limits of every finite nonempty diagram. -/
@[stacks 04AU "finite nonempty limits"]
class HasFiniteNonemptyLimits : Prop where
  /-- A finite nonempty shape admits limits in the ambient category. -/
  out (J : Type) [SmallCategory J] [FinCategory J] [Nonempty J] :
    HasLimitsOfShape J C

namespace HasFiniteNonemptyLimits

end HasFiniteNonemptyLimits

/-- A category has finite nonempty colimits if it has colimits of every finite nonempty diagram. -/
@[stacks 04AW "finite nonempty colimits"]
class HasFiniteNonemptyColimits : Prop where
  /-- A finite nonempty shape admits colimits in the ambient category. -/
  out (J : Type) [SmallCategory J] [FinCategory J] [Nonempty J] :
    HasColimitsOfShape J C

namespace HasFiniteNonemptyColimits

end HasFiniteNonemptyColimits

namespace HasFiniteNonemptyLimits

end HasFiniteNonemptyLimits

end CategoryTheory.Limits

