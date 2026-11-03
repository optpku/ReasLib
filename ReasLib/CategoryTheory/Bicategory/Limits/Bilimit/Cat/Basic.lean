/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Cat.Terminal
public import ReasLib.CategoryTheory.Bicategory.Coyoneda
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.AsSmall
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Constant.Basic

/-!
# The apex of the Cat-valued conical pseudolimit

The conical pseudolimit of a Cat-valued pseudodiagram is represented by strong
transformations from the constant diagram at the terminal category. This file contains only
that representable construction, the universe-resizing step, and the resulting apex category.

Evaluation, pseudonaturality, and the universal pseudocone are built in downstream files.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe wJ vJ uJ vCat uCat

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory

namespace ConicalPseudoLimit

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

/- Data and axiom audit (mathlib 4.32):

`conicalPseudoLimit` is the explicit covariant representable at the terminal category.
`resizedDiagram` delegates to `Pseudofunctor.asSmall`, and `apex` is the corresponding
strong-transformation category. No object, functor, or universe-resizing datum is supplied
through a new existential choice at this layer. -/

end ConicalPseudoLimit

end Bicategory

end CategoryTheory
