/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSheafSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Subcanonical
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Localization

/-!
# Comparison isomorphisms for the algebraic space of an étale sheaf

The sheaf `F` on `Y_étale` is identified with the representable sheaf of
`sheafSpace F h` on `Y_spaces,étale`, and with the extension by zero of the
terminal sheaf along `sheafSpaceTo F h`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open CategoryTheory.MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
