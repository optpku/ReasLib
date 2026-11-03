/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Homological
import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Morphism
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.33.8

The textbook statement is the homological-functor image of a sequential
homotopy colimit.  Its canonical owner is the generic sequential diagram API,
not a chosen family `K n`, successor maps, and a particular telescope
triangle.  The presentation-level declarations below remain available when
concrete cocone legs or the comparison map are needed.

The tagged intrinsic result is
`CategoryTheory.HomotopyColimit.IsOf.existsImageIsColimit`.
-/

#check @CategoryTheory.HomotopyColimit.Presentation.toCocone
#check @CategoryTheory.HomotopyColimit.Presentation.triangle
#check @CategoryTheory.HomotopyColimit.Presentation.ofTriangle

