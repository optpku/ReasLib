/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf.H

@[expose] public section

open CategoryTheory

universe u

#check (AlgebraicGeometry.Scheme.Over.GlobalSections.functor_isRepresentable :
  ∀ (S : AlgebraicGeometry.Scheme.{u}),
    (AlgebraicGeometry.Scheme.Over.GlobalSections.functor S).IsRepresentable)

/- Example 38.35.2: on schemes over a nonempty base `S`, the h topology is not
subcanonical. The underlying structure presheaf is represented by `𝔸¹_S` but is not a sheaf. -/

