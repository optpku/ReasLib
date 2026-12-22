/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward
public import ReasLib.CategoryTheory.Functor.OverIso

/-!
# The unit of pushforward for fibered categories

For `u : C ⥤ D` and `p : S ⥤ C`, the pushforward construction has a canonical functor
`S ⥤ u ₚ p`.  This module owns that functor and its projection-level interface, independently
of any bundled presentation of `p` or of a particular proof of the pushforward universal
property.
-/

@[expose] public section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Limits
open scoped _root_.CategoryTheory.Functor

namespace Functor.Pushforward

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

namespace Prelocalized

/-- The object of the prelocalized pushforward selected by an object of `S`. -/
@[stacks 04WG "prelocalized pushforward unit object"]
def obj (u : C ⥤ D) (p : S ⥤ C) (x : S) : u ₚₚ p :=
  { fst :=
      { left := u.obj (p.obj x)
        right := p.obj x
        hom := 𝟙 (u.obj (p.obj x)) }
    snd := x
    iso := Iso.refl (p.obj x) }

namespace functor

end functor

end Prelocalized

namespace Unit

namespace functor

end functor

namespace Explicit

end Explicit

end Unit

end Functor.Pushforward

end CategoryTheory
