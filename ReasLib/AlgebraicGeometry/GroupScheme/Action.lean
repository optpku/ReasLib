/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import ReasLib.AlgebraicGeometry.GroupScheme

/-!
# Actions of group schemes

For a group scheme `G` over `S`, `Action G` is the category of schemes over `S` with a
`G`-action, with equivariant morphisms. These actions are modules over the underlying
monoid object in the cartesian monoidal category of schemes over `S`.

The module also defines the trivial action on the terminal object, the base scheme `S`
viewed over itself.
-/

@[expose] public section

universe u

open CategoryTheory
open MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.GroupScheme

/-- The category of actions of a group scheme over a scheme, with equivariant morphisms. -/
abbrev Action {S : Scheme.{u}} (G : Grp (Over S)) : Type (u + 1) :=
  Mod (Over S) G.X

/-- The trivial action of a group scheme on the terminal scheme over its base. -/
def trivialAction {S : Scheme.{u}} (G : GroupScheme S) : Action G :=
  Mod.trivialAction G.toMon (𝟙_ (Over S))

/-- The underlying object of the trivial action is the terminal scheme over the base. -/
theorem trivialAction_X {S : Scheme.{u}} (G : GroupScheme S) :
    (trivialAction G).X = 𝟙_ (Over S) := rfl

end AlgebraicGeometry.GroupScheme
