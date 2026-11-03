/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Symmetry.Equivalence
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Symmetry.Swap.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Symmetry of full-subbicategory two-fibre products

The selected swap and all of its comparison cells are lifted from the ordinary explicit
pseudo-pullback symmetry. This file adds only the full-subbicategory owner and its forgetful
computations.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v w vB

namespace CategoryTheory

open BasedCategory Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace TwoFibreProduct

variable
  {P : ObjectProperty
    (BasedCategory.{max v vB, max w (max u (max v vB))} C)}

variable {X Y S : P.FullSubbicategory}

end TwoFibreProduct

end CategoryTheory
