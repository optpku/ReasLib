/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.SmallToBig.Comparison
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.InducedTopology

/-!
# Sections of small-to-big pro-étale inverse images

The big inverse image of a small pro-étale sheaf evaluates as global sections
of its small inverse image and satisfies fpqc descent.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped MorphismOfTopoiIn

universe u v w

namespace AlgebraicGeometry.ChosenBigProetaleSite

open SmallToBig

end AlgebraicGeometry.ChosenBigProetaleSite
