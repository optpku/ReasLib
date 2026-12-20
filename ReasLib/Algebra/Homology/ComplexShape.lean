/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Total complex shapes

This file gives typeclass-facing names to Mathlib's `Relator.RightTotal` and
`Relator.LeftTotal` conditions on a complex shape.  The wrappers make canonical shape facts
available to typeclass search while the public API continues to use the standard relation
predicates.
-/

@[expose] public section

universe w

namespace ComplexShape

variable {ι : Type w} (c : ComplexShape ι)

/-- A complex shape has an incoming index at every degree. -/
@[stacks 01A2 "complex shapes with incoming indices"]
class HasIncoming : Prop where
  /-- The differential relation is right total. -/
  rightTotal : Relator.RightTotal c.Rel

/-- A complex shape has an outgoing index at every degree. -/
@[stacks 01A2 "complex shapes with outgoing indices"]
class HasOutgoing : Prop where
  /-- The differential relation is left total. -/
  leftTotal : Relator.LeftTotal c.Rel

namespace up'

end up'

namespace down'

end down'

namespace up

end up

namespace down

end down

end ComplexShape
