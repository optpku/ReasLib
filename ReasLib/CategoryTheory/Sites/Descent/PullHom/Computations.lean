/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Sites.Descent.PullHom.Basic

/-!
# Composite and comparison computations for `pullHom`

This module records the expanded composite and pseudofunctor-comparison calculations for
`Pseudofunctor.LocallyDiscreteOpToCat.pullHom`.
-/

@[expose] public section

universe u v uX vX

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u} [Category.{v} C]

namespace Pseudofunctor.LocallyDiscreteOpToCat

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vX, uX}}

end Pseudofunctor.LocallyDiscreteOpToCat

end CategoryTheory
