/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Graph.Equivalence
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Graph equivalences for explicit two-fibre products

The identity-leg graph and its canonical equivalence. The equivalence coherence is inherited
from the ambient graph equivalence through the generic full-subbicategory lift.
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

variable {X Y : P.FullSubbicategory}

/- Data audit: `graph.equivalence` delegates all non-`Prop` inverse and coherence data to
`BasedCategory.PseudoPullback.graph.equivalence` and changes only the bicategorical owner via
`ObjectProperty.FullSubbicategory.equivalenceOfAmbient`. -/

end TwoFibreProduct

end CategoryTheory
