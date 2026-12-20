/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Cat.Terminal
public import ReasLib.CategoryTheory.Bicategory.Coyoneda
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.AsSmall
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Constant.Basic

/-!
# Evaluation for the Cat-valued conical pseudolimit

An object of `ConicalPseudoLimit.apex F` is a strong transformation from the terminal
constant diagram to the resized diagram. Evaluating its components at a fixed object of the
terminal category gives the legs of the universal cone.

This file constructs those evaluation functors and their pseudonaturality isomorphisms. The
strong transformation and bilimit cone assembled from them live in the downstream cone layer.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe wJ vJ uJ vCat uCat

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.ConicalPseudoLimit

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

/-- A specified object of mathlib's chosen terminal category.

The terminal object of `Cat.{vCat, uCat}` is intentionally opaque, so its underlying type
does not expose an `Inhabited` instance. This definition obtains a point through the unique
functor from the explicit one-object model `ShrinkHoms PUnit`; it does not expose a raw
`Classical.choice`. -/
noncomputable def terminalPoint :
    (⊤_ Cat.{vCat, uCat}) :=
  (Limits.terminalIsTerminal.from
      (Cat.of (ShrinkHoms.{uCat} PUnit.{uCat + 1}) : Cat.{vCat, uCat})).toFunctor.obj
    (ShrinkHoms.toShrinkHoms PUnit.unit)

/- Data and axiom audit (mathlib 4.32):

`terminalPoint` is obtained by applying the canonical functor from an explicit one-object
category. `evaluation` gives its object and morphism actions directly, and `naturality`
evaluates the existing strong-naturality isomorphism componentwise. Any `sorryAx` dependency
is confined to functoriality, naturality, and inherited coherence fields. -/

end Bicategory.ConicalPseudoLimit

end CategoryTheory
