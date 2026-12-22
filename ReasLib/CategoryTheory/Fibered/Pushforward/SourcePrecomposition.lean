/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Source precomposition for pushforward

For the prelocalized pushforward source `u ₚₚ p`, precomposing the comma arrow of an object
with a morphism in `D` gives a canonical lift for the source projection.  The construction is
independent of localization, a chosen cleavage, and any topology; later pushforward arguments
use it as their raw cartesian chart.
-/

@[expose] public section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Limits
open scoped _root_.CategoryTheory.Functor

namespace Functor.Pushforward.Source

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- Lemma 8.12.6 (tag 04WG): the source object obtained by precomposing the comma arrow of
`Y : u ₚₚ p` with `f : V ⟶ Y.fst.left`. -/
@[stacks 04WG "source precomposition object"]
def precomposeObj {u : C ⥤ D} {p : S ⥤ C} (Y : u ₚₚ p) {V : D}
    (f : V ⟶ Y.fst.left) : u ₚₚ p :=
  { fst :=
      { left := V
        right := Y.fst.right
        hom := f ≫ Y.fst.hom }
    snd := Y.snd
    iso := Y.iso }

namespace precomposeHom

end precomposeHom

namespace precomposeFactor

end precomposeFactor

end Functor.Pushforward.Source

end CategoryTheory
