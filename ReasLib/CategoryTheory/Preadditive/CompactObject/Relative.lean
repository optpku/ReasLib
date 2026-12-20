/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Preadditive.CompactObject

@[expose] public section

/-!
# Compactness relative to an object property

This module refines compactness by restricting which ambient coproducts are tested.  The
coproduct is still computed in the original category; only its colimit object is required to
satisfy the chosen object property.
-/

open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open Opposite

universe w v u

namespace CategoryTheory

variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- An object `K` is compact on `P` when its preadditive coyoneda functor preserves every
ambient coproduct whose specified colimit object satisfies `P`.

The colimit is taken in `D`, not in `P.FullSubcategory`. -/
@[stacks 09J7 "relative compactness"]
def IsCompactObjectOn (P : ObjectProperty D) (K : D) : Prop :=
  ∀ (I : Type v) (F : Discrete I ⥤ D) (c : Cocone F),
    IsColimit c → P c.pt →
      PreservesColimit F (preadditiveCoyoneda.obj (op K))

namespace IsCompactObjectOn

end IsCompactObjectOn

end CategoryTheory
