/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction

@[expose] public section

/-!
# Derived pullback-pushforward adjunctions on ringed sites

The total left- and right-derived functors form an adjunction once their two composite-derived
universal properties are supplied.  Those properties are packaged by the generic
`CategoryTheory.Adjunction.TotalDerived.HasPair`; they remain an explicit input until proved, so
proof debt never selects observable unit or counit data.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

namespace DerivedAdjunction

end DerivedAdjunction

section

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

/- The short name above is the canonical owner.  The descriptive spelling below preserves an
established name; it carries no additional data and inherits the same explicit
`DerivedAdjunction.HasPair` certificate. -/

end

end RingedSite.Hom
